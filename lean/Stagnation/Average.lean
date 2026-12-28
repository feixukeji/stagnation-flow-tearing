import Stagnation.Parity

/-! Time averages in an energy space. They commute with the mass operator,
and turn the weak time equation into a strong one for the averaged field. -/
open Set Filter Topology Tearing MeasureTheory
noncomputable section
namespace Stagnation.Comoving
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

def avg (y : ℝ → X) (h t : ℝ) := ∫ r in (0:ℝ)..1, y (t+h*r)
def diff (y : ℝ → X) (h t : ℝ) := h⁻¹ • (y (t+h)-y t)

@[simp] theorem avg_zero (y : ℝ → X) (t : ℝ) : avg y 0 t = y t := by
  simp [avg, intervalIntegral.integral_const]

theorem avg_eq (y : ℝ → X) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    avg y h t = h⁻¹ • ∫ r in t..t+h, y r := by
  unfold avg
  rw [intervalIntegral.integral_comp_add_mul _ hh.ne',mul_zero,add_zero,mul_one]

theorem avg_cont {y : ℝ → X} (hy : Continuous y) :
    Continuous (fun p : ℝ × ℝ => avg y p.1 p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : (ℝ × ℝ) × ℝ => y (p.1.2 + p.1.1*p.2))
  fun_prop

theorem avg_slice {y : ℝ → X} (hy : Continuous y) (h : ℝ) : Continuous (avg y h) :=
  (avg_cont hy).comp ((continuous_const (y := h)).prodMk continuous_id)

theorem avg_deriv {y : ℝ → X} (hy : Continuous y) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    HasDerivAt (avg y h) (diff y h t) t := by
  let z := fun u => ∫ r in (0:ℝ)..u, y r
  have d : ∀ u, HasDerivAt z (y u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hy.intervalIntegrable _ _)
      (hy.stronglyMeasurableAtFilter _ _) hy.continuousAt
  have d' : HasDerivAt (fun s => z (s+h)) (y (t+h)) t := by
    simpa [Function.comp_def] using (d (t+h)).scomp t ((hasDerivAt_id' t).add_const h)
  have e : avg y h = fun s => h⁻¹ • (z (s+h)-z s) := by
    funext s
    rw [avg_eq y hh]
    unfold z
    rw [intervalIntegral.integral_interval_sub_left (hy.intervalIntegrable _ _)
      (hy.intervalIntegrable _ _)]
  rw [e]
  exact (d'.fun_sub (d t)).const_smul _

theorem average_mass {y f : ℝ → X} (M : X →L[ℂ] X) {ν : ℝ}
    (cy : Continuous y) (cf : Continuous f)
    (d : ∀ s > 0, HasDerivAt (fun r => M (y r)) (M (f s) - ν • y s) s)
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    M (avg f h t - diff y h t) = ν • avg y h t := by
  have m := M.continuous.comp cf
  have a : Continuous (fun r => ν • y r) := continuous_const.smul cy
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun r => M (y r)) (f' := fun r => M (f r) - ν • y r)
    (show t ≤ t+h by linarith) (M.continuous.comp cy).continuousOn
    (fun s hs => d s (ht.trans_lt hs.1))
    ((m.sub a).intervalIntegrable _ _)
  erw [intervalIntegral.integral_sub (m.intervalIntegrable _ _) (a.intervalIntegrable _ _),
    M.intervalIntegral_comp_comm (cf.intervalIntegrable _ _),intervalIntegral.integral_smul] at e
  rw [avg_eq f hh,avg_eq y hh,diff,map_sub,ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower,map_sub,← e,smul_sub]
  rw [sub_sub_cancel,smul_comm]

end Stagnation.Comoving
