import Stagnation.Grow.Displacement

/-! The weight G(x)/x keeps the layer mismatch exact at every x. -/
open Set Filter Topology Tearing MeasureTheory
noncomputable section
namespace Stagnation.Grow

def weight := dslope G 0
def slope (x : ℝ) := (deriv G x-weight x)/x

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight,dG_eq]
theorem weight_eq (x : ℝ) : x*weight x = G x := by
  simpa [weight] using sub_smul_dslope G 0 x

theorem weight_pos {x : ℝ} (hx : 0 < x) : 0 < weight x :=
  pos_of_mul_pos_right ((G_pos hx).trans_eq (weight_eq x).symm) hx.le

theorem weight_bound {x : ℝ} (hx : 0 < x) : |weight x| ≤ 1 := by
  rw [abs_of_pos (weight_pos hx)]
  apply le_of_mul_le_mul_left _ hx
  rw [weight_eq,mul_one]; exact G_small hx.le

theorem weight_lower {x : ℝ} (hx : 0 < x) : 1-x^2/2 ≤ weight x := by
  have e : x ≤ ∫ z in (0:ℝ)..x, Real.exp (z^2/2) := by
    have c : Continuous (fun z : ℝ => Real.exp (z^2/2)) := by fun_prop
    simpa using intervalIntegral.integral_mono_on (μ := volume) hx.le
      (intervalIntegrable_const (c := (1:ℝ))) (c.intervalIntegrable 0 x)
      (fun z _ => Real.one_le_exp (by positivity))
  apply le_of_mul_le_mul_left _ hx
  rw [weight_eq,G,mul_comm x]
  exact mul_le_mul (by linarith [Real.add_one_le_exp (-(x^2)/2)]) e hx.le (Real.exp_pos _).le

theorem slope_bound {x : ℝ} (hx : 0 < x) : |slope x| ≤ 2*x := by
  rw [slope,abs_div,abs_of_pos hx,div_le_iff₀ hx,abs_le,dG_eq]
  have h := (abs_le.mp (weight_bound hx)).2
  constructor <;> nlinarith [weight_lower hx,G_small hx.le,G_pos hx]

theorem slope_bound_abs (x : ℝ) : |slope x| ≤ 2*|x| := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have a : weight (-x) = weight x := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr h.ne)
      rw [weight_eq,neg_mul,weight_eq,G_odd]
    have b : slope (-x) = -slope x := by
      simp only [slope,a,dG_eq,G_odd,neg_mul_neg,div_neg]
    simpa only [b,abs_neg,abs_of_neg h] using slope_bound (neg_pos.mpr h)
  · simp [slope]
  simpa [abs_of_pos h] using slope_bound h

theorem weight_cont : Continuous weight := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x = 0
  · subst x; exact continuousAt_dslope_same.mpr (G_deriv 0).differentiableAt
  exact (continuousAt_dslope_of_ne h).mpr G_cont.continuousAt

theorem slope_cont : Continuous slope := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x = 0
  · subst x
    rw [ContinuousAt,show slope 0 = 0 by simp [slope]]
    have e : Continuous (fun x : ℝ => 2*|x|) := by fun_prop
    exact squeeze_zero_norm (fun x => slope_bound_abs x)
      (by simpa only [abs_zero,mul_zero] using e.tendsto 0)
  exact (dG_cont.continuousAt.sub weight_cont.continuousAt).div continuousAt_id h

theorem weight_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt weight (slope x) x := by
  have e : weight =ᶠ[𝓝 x] (fun y => G y / y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [eq_div_iff (ne_of_gt hy),mul_comm,weight_eq]
  have d := ((G_deriv x).div (hasDerivAt_id' x) hx.ne').congr_of_eventuallyEq e
  refine d.congr_deriv ?_
  rw [slope,dG_eq,← weight_eq x]
  field_simp

theorem weight_tail {x : ℝ} (hx : 0 < x) : x^2*|weight x| ≤ 2 := by
  rw [abs_of_pos (weight_pos hx),sq,mul_assoc,weight_eq]; exact G_tail hx

theorem slope_tail {x : ℝ} (hx : 0 < x) : x^2*|slope x| ≤ 44 := by
  have e := dG_weight hx.le
  have g := (le_abs_self _).trans (Comoving.G_le_four hx)
  have r := abs_sub (deriv G x) (weight x)
  rw [slope,abs_div,abs_of_pos hx,← mul_div_assoc,div_le_iff₀ hx]
  have f := mul_le_mul_of_nonneg_left r hx.le
  rw [mul_add,abs_of_pos (weight_pos hx),weight_eq] at f
  linarith only [mul_le_mul_of_nonneg_left (show x * |deriv G x-weight x| ≤ 44 by
    linarith only [e,g,f]) hx.le]

theorem slope_uniform {x : ℝ} (hx : 0 < x) : |slope x| ≤ 44 := by
  rcases le_total x 1 with h|h
  · linarith [slope_bound hx]
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (n := 2) h)).trans (slope_tail hx)

theorem weight_smooth : C1b weight slope :=
  ⟨BddM.of_continuous weight_cont ⟨1,fun _ => weight_bound⟩,
   BddM.of_continuous slope_cont ⟨44,fun _ => slope_uniform⟩,
   weight_cont,slope_cont,fun _ => weight_deriv⟩

end Stagnation.Grow
