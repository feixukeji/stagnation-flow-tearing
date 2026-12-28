import Stagnation.FourierPlane

/-! Statements of the linear results. Well-posedness is part of the goals.
The only parameters fixed before taking the large-S limit are P and the
ones explicitly quantified inside each statement. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Stagnation

/-- Physical plane operator, defined by the Fourier Cauchy problem of §3.
At positive S and nonnegative P this is an explicit composition of the
scaled real Plancherel map, the direct integral of the full-line wave
solutions, and the inverse Plancherel map. -/
def linear (P S : ℝ) : ℝ → Operator :=
  if h : 0 ≤ P ∧ 0 < S then Slices.propagator h.1 h.2 else 0

def PlaneEvolution (P : ℝ) {S : ℝ} (hs : 0 < S) (E : ℝ → Operator) : Prop :=
  ∀ u : Data, Slices.FourierSolves P hs u (fun t => E t u) ∧
    ∀ v, Slices.FourierSolves P hs u v → ∀ t ≥ 0, v t = E t u

def WellPosed (P : ℝ) : Prop :=
  ∀ S : ℝ, ∀ hs : 0 < S, PlaneEvolution P hs (linear P S) ∧
    (∀ T ≥ 0, BddAbove ((fun t => ‖linear P S t‖) '' Icc 0 T)) ∧
    ∀ k > 0, Wave.Evolves P S k (Wave.evolution P S k)

def M (P S t : ℝ) : ℝ := ‖linear P S t‖
def peak (P S t : ℝ) : ℝ := sSup (M P S '' Icc 0 t)

def W (S : ℝ) := S ^ (2/7:ℝ)
def prefactor (S : ℝ) := S ^ (5/28:ℝ)
def mu (q : ℝ) := J * β ^ (1/3:ℝ) * q ^ (7/3:ℝ)
def rate (P q : ℝ) := (β*q) ^ (2/3:ℝ) * root P (mu q)
def m (P : ℝ) := sSup (rate P '' Ioi 0)
def I (P q t : ℝ) := ∫ u in (0:ℝ)..t, rate P (q * Real.exp (-u))
def B (P t : ℝ) := sSup ((fun q => I P q t) '' Ioi 0)

def LayerLaw (P : ℝ) : Prop :=
  (∀ l > 0, ∃! U : Layer P, Layer.cost l U = -H P l) ∧
  (∀ μ ≥ 0, 0 < root P μ ∧ H P (root P μ) = μ ∧
    ∀ l > 0, H P l = μ → l = root P μ)

def Maxima (P : ℝ) : Prop :=
  IsGreatest (rate P '' Ioi 0) (m P) ∧
  ∀ t > 0, IsGreatest ((fun q => I P q t) '' Ioi 0) (B P t)

def FixedTime (P T : ℝ) : Prop :=
  Tendsto (fun S => Real.log (M P S T) / W S) atTop (𝓝 (B P T))

def OnCompacts (P T : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∀ ε > 0, ∀ᶠ S in atTop, ∀ q ∈ Icc a b,
    |Real.log (gain P S (q * S ^ (3/7:ℝ)) T) / W S - I P q T| < ε

def Optimal (T : ℝ) : Prop :=
  ∃ q > 0, I 0 q T = B 0 T ∧
    (∀ r > 0, I 0 r T = B 0 T → r = q) ∧
    ∀ S k : ℕ → ℝ, Tendsto S atTop atTop → (∀ n, 0 < k n) →
      Tendsto (fun n => (Real.log (gain 0 (S n) (k n) T) - Real.log (M 0 (S n) T)) /
        W (S n)) atTop (𝓝 0) →
      Tendsto (fun n => k n / S n ^ (3/7:ℝ)) atTop (𝓝 q)

/-- K₀ = c S^(3/8), so κ(0) = c S^(-1/8). -/
def Quarter (P T : ℝ) : Prop :=
  ∀ c > 0, Tendsto (fun S : ℝ => Real.log (gain P S (c * S ^ (3/8:ℝ)) T) /
    S ^ (1/4:ℝ)) atTop
    (𝓝 ((β*c) ^ (2/3:ℝ) * root P 0 * (3/2) * (1 - Real.exp (-2*T/3))))

def TheoremA : Prop := ∀ P : ℝ, 0 ≤ P →
  WellPosed P ∧ LayerLaw P ∧ Maxima P ∧ root 0 0 = 1 ∧
  ∀ T > 0, FixedTime P T ∧ OnCompacts P T ∧ (P = 0 → Optimal T) ∧ Quarter P T

def shortScale (S t : ℝ) := (1 + Real.sqrt S * t) ^ (5/6:ℝ)

def ShortPeak (P T : ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ S in atTop, ∀ t ∈ Icc 0 T, W S * t ≤ 1 →
    c * shortScale S t ≤ peak P S t ∧ peak P S t ≤ C * shortScale S t

def LatePeak (P T : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ e : ℝ → ℝ, Antitone e ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ S in atTop, ∀ t ∈ Icc 0 T, 1 ≤ W S * t →
      |Real.log (peak P S t) - (5/28 * Real.log S + W S * B P t)| ≤ C + e S * (W S * t)

def TheoremB : Prop := ∀ P : ℝ, 0 ≤ P →
  WellPosed P ∧ ∀ T > 0, ShortPeak P T ∧ LatePeak P T

def Safe (P S ε D T : ℝ) : Prop :=
  ∀ u : Data, ‖u‖ ≤ ε → ∀ t ∈ Icc 0 T, ‖linear P S t u‖ ≤ D

def Cross (P S ε D T : ℝ) : Prop :=
  ∃ u : Data, ‖u‖ ≤ ε ∧ ∃ t ∈ Ico 0 T, D < ‖linear P S t u‖

/-- Infimum of hitting times. The empty set has infimum +∞. -/
def first (P S ε D : ℝ) : ℝ≥0∞ :=
  ⨅ t : ℝ, ⨅ (_ : 0 ≤ t), ⨅ u : Data, ⨅ (_ : ‖u‖ ≤ ε),
    ⨅ (_ : D ≤ ‖linear P S t u‖), ENNReal.ofReal t

def Comparable (t : ℝ → ℝ≥0∞) (a : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ S in atTop,
    ENNReal.ofReal (c * a S) ≤ t S ∧ t S ≤ ENNReal.ofReal (C * a S)

def Equivalent (t : ℝ → ℝ≥0∞) (a : ℝ → ℝ) : Prop :=
  ∀ η ∈ Ioo (0:ℝ) 1, ∀ᶠ S in atTop,
    ENNReal.ofReal ((1-η) * a S) ≤ t S ∧ t S ≤ ENNReal.ofReal ((1+η) * a S)

/-- Strict liminf and limsup comparisons are written using eventual margins. -/
def Thresholds (P : ℝ) : Prop :=
  (∀ S > 0, ∀ D > 0, ∀ T ≥ 0, IsGreatest {ε | 0 ≤ ε ∧ Safe P S ε D T}
    (D / peak P S T)) ∧
  ∀ ε D : ℝ → ℝ, (∀ᶠ S in atTop, 0 < ε S ∧ ε S < D S) →
    let R := fun S => D S / ε S
    let L := fun S => Real.log (R S / prefactor S)
    let t := fun S => first P S (ε S) (D S)
    Tendsto R atTop atTop →
    (Tendsto (fun S => R S / prefactor S) atTop (𝓝 0) →
      Comparable t (fun S => R S ^ (6/5:ℝ) / Real.sqrt S)) ∧
    ((∃ c > 0, ∃ C > 0, ∀ᶠ S in atTop, c * prefactor S ≤ R S ∧ R S ≤ C * prefactor S) →
      Comparable t (fun S => (W S)⁻¹)) ∧
    (Tendsto L atTop atTop → Tendsto (fun S => L S / W S) atTop (𝓝 0) →
      Equivalent t (fun S => L S / (m P * W S))) ∧
    (∀ a > 0, Tendsto (fun S => Real.log (R S) / W S) atTop (𝓝 a) →
      ∀ u > 0, B P u = a → Tendsto t atTop (𝓝 (ENNReal.ofReal u))) ∧
    ∀ T > 0,
      ((∃ b > B P T, ∀ᶠ S in atTop, b ≤ Real.log (R S) / W S) →
        ∀ᶠ S in atTop, Safe P S (ε S) (D S) T) ∧
      ((∃ b < B P T, ∀ᶠ S in atTop, Real.log (R S) / W S ≤ b) →
        ∀ᶠ S in atTop, Cross P S (ε S) (D S) T)

def PropositionTimes : Prop := ∀ P : ℝ, 0 ≤ P → WellPosed P ∧ Thresholds P
end Stagnation
