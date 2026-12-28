import MathlibImports
import Stagnation.Layer

/-! The two linear Cauchy problems. We work in physical coordinates for the
plane problem and in the sheet coordinate for a single stretched wave.
All spatial derivatives on L² data are distributional. -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Stagnation

def G (x : ℝ) := Real.exp (-(x^2)/2) * ∫ z in (0:ℝ)..x, Real.exp (z^2/2)
def β : ℝ := (sSup (range G))⁻¹
def F (x : ℝ) := β * G x
def J : ℝ := ∫ x in Ioi (0:ℝ), G x ^ 2
def δ (S : ℝ) := (Real.sqrt S)⁻¹

abbrev Plane := ℝ × ℝ
abbrev Vec := EuclideanSpace ℝ (Fin 2)
abbrev Field := Lp Vec 2 (volume : Measure Plane)

def dr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E) (x : Plane) :=
  fderiv ℝ f x (1,0)
def dy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E) (x : Plane) :=
  fderiv ℝ f x (0,1)
def grad (φ : Plane → ℝ) (x : Plane) : Vec := !₂[dr φ x, dy φ x]
def lap (φ : Plane → Vec) (x : Plane) := dr (dr φ) x + dy (dy φ) x
def divTest (φ : Plane → Vec) := ∀ x, dr φ x 0 + dy φ x 1 = 0

/-- Orthogonality to the gradients of all compact smooth scalar tests. -/
def sol : Submodule ℝ Field :=
  (Submodule.span ℝ {w : Field | ∃ φ : Plane → ℝ, ContDiff ℝ ∞ φ ∧
    HasCompactSupport φ ∧ (w : Plane → Vec) =ᵐ[volume] grad φ})ᗮ

/-- In order, the velocity and magnetic perturbations. -/
abbrev Data := WithLp 2 (sol × sol)
abbrev Operator := Data →L[ℝ] Data

theorem data_norm (U : Data) : ‖U‖^2 = ‖(U.fst : Field)‖^2 + ‖(U.snd : Field)‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

def pair (w : Field) (φ : Plane → Vec) := ∫ x, ⟪φ x, w x⟫_ℝ

/-- Adjoint of -u₀·∇ + σ (·∇)u₀ + ν Δ. -/
def stretch (σ ν : ℝ) (φ : Plane → Vec) (x : Plane) : Vec :=
  (-x.1) • dr φ x + x.2 • dy φ x + σ • !₂[-φ x 0, φ x 1] + ν • lap φ x

/-- Adjoint of B₀·∇ + σ (·∇)B₀. -/
def tension (S σ : ℝ) (φ : Plane → Vec) (x : Plane) : Vec :=
  (-F (x.1 / δ S)) • dy φ x + !₂[σ * deriv F (x.1 / δ S) / δ S * φ x 1, 0]

/-- Pressure is eliminated only in momentum. Induction is tested against
all vector tests. Both components of U are solenoidal at every time. -/
def Solves (P S : ℝ) (U₀ : Data) (U : ℝ → Data) : Prop :=
  U 0 = U₀ ∧ ContinuousOn U (Ici 0) ∧
  ∀ φ : Plane → Vec, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t ≥ 0,
    (divTest φ → HasDerivWithinAt (fun s => pair (U s).fst φ)
      (pair (U t).fst (stretch (-1) (P/S) φ) + pair (U t).snd (tension S 1 φ)) (Ici 0) t) ∧
    HasDerivWithinAt (fun s => pair (U s).snd φ)
      (pair (U t).snd (stretch 1 (1/S) φ) + pair (U t).fst (tension S (-1) φ)) (Ici 0) t

def Evolves (P S : ℝ) (E : ℝ → Operator) : Prop :=
  ∀ U₀ : Data, Solves P S U₀ (fun t => E t U₀) ∧
    ∀ U, Solves P S U₀ U → ∀ t ≥ 0, U t = E t U₀

def evolution (P S : ℝ) : ℝ → Operator := Classical.epsilon (Evolves P S)

theorem evolution_spec {P S : ℝ} (h : ∃ E, Evolves P S E) : Evolves P S (evolution P S) :=
  Classical.epsilon_spec h

namespace Wave

abbrev CVec := EuclideanSpace ℂ (Fin 2)
abbrev CField := Lp CVec 2 (volume : Measure ℝ)
abbrev State := WithLp 2 (CField × CField)
def K (k t : ℝ) := k * Real.exp (-t)
def κ (S k t : ℝ) := δ S * K k t
def gradK (κ : ℝ) (φ : ℝ → ℂ) (x : ℝ) : CVec := !₂[deriv φ x, Complex.I * κ * φ x]
def solK (κ : ℝ) : Submodule ℂ CField :=
  (Submodule.span ℂ {w : CField | ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧
    HasCompactSupport φ ∧ (w : ℝ → CVec) =ᵐ[volume] gradK κ φ})ᗮ
abbrev Initial (S k : ℝ) := WithLp 2 (solK (κ S k 0) × solK (κ S k 0))
def embed {S k : ℝ} (u : Initial S k) : State := WithLp.toLp 2 (u.fst.val, u.snd.val)

/-- Both parities on the full line. Physical fields are (κg, ig') and (iκa, -a'). -/
def g (S k t : ℝ) (u : State) (x : ℝ) := u.fst x 0 / κ S k t
def a (S k t : ℝ) (u : State) (x : ℝ) := u.snd x 0 / (Complex.I * κ S k t)
def L (κ : ℝ) (φ : ℝ → ℂ) (x : ℝ) := (κ:ℂ)^2 * φ x - deriv (deriv φ) x
def transport (φ : ℝ → ℂ) (x : ℝ) := -(φ x + x * deriv φ x)
def mulF (φ : ℝ → ℂ) (x : ℝ) := (F x : ℂ) * φ x
/-- M(Fφ) = L(Fφ) + F''φ, including the neutral line. -/
def force (κ : ℝ) (φ : ℝ → ℂ) (x : ℝ) :=
  L κ (mulF φ) x + Complex.ofReal (deriv (deriv F) x) * φ x
def test (u φ : ℝ → ℂ) : ℂ := ∫ x, u x * φ x

def Solves (P S k : ℝ) (u₀ : Initial S k) (U : ℝ → State) : Prop :=
  U 0 = embed u₀ ∧ ContinuousOn U (Ici 0) ∧
  ∀ t ≥ 0, (U t).fst ∈ solK (κ S k t) ∧ (U t).snd ∈ solK (κ S k t) ∧
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    HasDerivWithinAt (fun s => test (a S k s (U s)) φ)
      (test (a S k t (U t)) (transport φ - L (κ S k t) φ) +
        K k t * test (g S k t (U t)) (mulF φ)) (Ici 0) t ∧
    HasDerivWithinAt (fun s => test (g S k s (U s)) (L (κ S k s) φ))
      (test (g S k t (U t)) (L (κ S k t) (transport φ)) -
       K k t * test (a S k t (U t)) (force (κ S k t) φ) -
       P * test (g S k t (U t)) (L (κ S k t) (L (κ S k t) φ))) (Ici 0) t

def Evolves (P S k : ℝ) (E : ℝ → Initial S k →L[ℂ] State) : Prop :=
  ∀ u₀, Solves P S k u₀ (fun t => E t u₀) ∧
    ∀ U, Solves P S k u₀ U → ∀ t ≥ 0, U t = E t u₀

def evolution (P S k : ℝ) : ℝ → Initial S k →L[ℂ] State :=
  Classical.epsilon (Evolves P S k)

end Wave
end Stagnation
