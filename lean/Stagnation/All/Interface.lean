import Stagnation.Window

/-! Bounds from §7. `K` is the positive initial longitudinal frequency
of `gain`. `sheet S K` is the paper's k, so kτ = Kt. All the gain bounds
include both parity blocks. The constants are uniform on [0,T]. -/
open Set Filter Topology Tearing MeasureTheory
open Stagnation.Comoving
noncomputable section
namespace Stagnation.All

def sheet (S K : ℝ) := K / Real.sqrt S
def tau (S t : ℝ) := Real.sqrt S * t
def cutoff (T : ℝ) := 5 * Real.exp T

def Large (P T : ℝ) : Prop :=
  ∃ C > 0, ∀ S ≥ 1, ∀ K > 0, cutoff T ≤ sheet S K →
    ∀ t ∈ Icc 0 T, gain P S K t ≤ C

def Odd (P T : ℝ) : Prop :=
  ∃ C > 0, ∀ S ≥ 1, ∀ K > 0, ∀ t ∈ Icc 0 T,
    ∀ (x : H10 × Wave.Even) (y : ℝ → H10 × Wave.Even),
      Differential H10 Wave.Even P S K x y →
      physicalSq S K t (y (clock t)) ≤
        (C * (1 + tau S t ^ (2/3 : ℝ)))^2 * physicalSq S K 0 x

/-- Local average estimate in the transported coordinate. `D` is the
resistive term Ma in L², `U` bounds the local flux (in applications
U ≤ C√b N_b). The averaging functional may be signed. -/
def LocalAverage (l : ℝ) (p : L2 →L[ℂ] ℂ) : Prop :=
  ‖p‖ ≤ 1 / √l ∧
  ∀ (v : L2) (u : ℝ), (∀ᵐ x ∂μp, x ≤ l → ‖v x‖ ≤ u) → ‖p v‖ ≤ u

def Avg : Prop :=
  ∃ C > 0, ∀ s : ℝ, ∀ K > 0, ∀ l > 0, ∀ p, LocalAverage l p →
    ∀ (a : H1) (g : H10) (D : L2) (U : ℝ),
    (∀ x ∈ Icc 0 l, ‖H1.f a x‖ ≤ U) →
    ‖p ((coupling K s : ℂ) • field s (H1.toL2 g) - D -
      ((r s ^ 2 : ℝ) : ℂ) • mulL (scaled V (time s)) (H1.toL2 a))‖ ≤
      C * (U + K * l * √l * ‖H1.d g‖ + ‖D‖ / √l)

/-- (high), for the bounded range left after `Large`. -/
def High (P T : ℝ) : Prop :=
  ∀ d > 0, ∃ C > 0, ∀ᶠ S in atTop, ∀ K > 0,
    d ≤ normalized S K → sheet S K ≤ cutoff T → ∀ t ∈ Icc 0 T,
    gain P S K t ≤ C * sheet S K ^ (-5/2 : ℝ) *
      Real.exp (C * (W S * t) * normalized S K ^ (-6/5 : ℝ))

/-- (two) after conversion by (norm). -/
def Two (P T : ℝ) : Prop :=
  ∀ R > 0, ∃ C > 0, ∀ S ≥ 1, ∀ K > 0, ∀ b ∈ Ioc (0:ℝ) 1,
    sheet S K ^ 2 ≤ R * b → ∀ t ∈ Icc 0 T,
    gain P S K t ≤ C / (b * √(sheet S K)) *
      Real.exp (C * t * (K * b + 1 / b^2))

/-- (small), including any fixed upper bound on K₀t. -/
def Small (P T : ℝ) : Prop :=
  ∀ L > 0, ∃ C > 0, ∀ S ≥ 1, ∀ K > 0, ∀ t ∈ Icc 0 T, K*t ≤ L →
    gain P S K t ≤ C * (1 + tau S t * √(sheet S K))

structure Bounds (P T : ℝ) : Prop where
  large : Large P T
  odd : Odd P T
  high : High P T
  two : Two P T
  small : Small P T

end Stagnation.All
