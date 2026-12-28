import Stagnation.Grow.SmallWeight

/-! Recovery trial. The test flux is
`exp(-d x) (G(x) + d (G(x)/x) (Φ(x/d)-x/d))`. -/
open Tearing Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
variable {P d : ℝ} (L : Layer P)

def correction (d : ℝ) := (d:ℂ) • mulH weight_smooth (damp d L.p L.g)
def outerCut (d : ℝ) := if hd : 0 < d then mulH (cut_smooth hd) profile else 0
def recovery (d : ℝ) := outerCut d + correction L d

theorem recovery_trace (hd : 0 < d) : p (recovery L d) = d*L.p := by
  rw [recovery,outerCut,dif_pos hd,correction,p_apply,H1.f_add,H1.f_smul,
    mulH_f (cut_smooth hd) _ le_rfl,mulH_f weight_smooth _ le_rfl,
    profile_trace,weight_zero,← p_apply,damp_zero hd]
  simp

theorem recovery_gap (hd : 0 < d) :
    H1.toL2 (recovery L d) - mulL G (H1.toL2 (displacement L d)) =
    (d:ℂ) • mulL weight (mulL (cut d) (rescale d⁻¹ L.w)) := by
  apply Lp.ext
  filter_upwards [H1.ae_eq (recovery L d),H1.ae_eq (displacement L d),
    Lp.coeFn_sub (H1.toL2 (recovery L d)) (mulL G (H1.toL2 (displacement L d))),
    mulL_ae Comoving.bddG (H1.toL2 (displacement L d)),
    Lp.coeFn_smul (d:ℂ) (mulL weight (mulL (cut d) (rescale d⁻¹ L.w))),
    mulL_ae weight_smooth.bm (mulL (cut d) (rescale d⁻¹ L.w)),
    mulL_ae (cut_smooth hd).bm (rescale d⁻¹ L.w),rescale_ae (inv_pos.mpr hd) L.w,
    Measure.QuasiMeasurePreserving.ae (dilation_null (inv_pos.mpr hd)) L.flux,ae_μp_pos]
      with x a b c e f g h i j hx
  rw [c,Pi.sub_apply,e,a,b,f,Pi.smul_apply,smul_eq_mul,g,h,i,j,inv_mul_eq_div]
  rw [recovery,outerCut,dif_pos hd,correction,displacement,H1.f_add,H1.f_smul,
    mulH_f (cut_smooth hd) _ hx.le,profile_f hx.le,mulH_f weight_smooth _ hx.le,
    damp_f hd _ _ hx.le,damp_f hd _ _ hx.le,raw,raw,← weight_eq x]
  push_cast; field_simp; ring

theorem weight_mul (g : L2) : ‖mulL weight g‖ ≤ ‖g‖ := by
  simpa using mulL_norm_le weight_smooth.bm zero_le_one (fun _ h => weight_bound h) g

theorem gap_cost (hd : 0 < d) :
    ‖H1.toL2 (recovery L d) - mulL G (H1.toL2 (displacement L d))‖^2 ≤ d^3 * ‖L.w‖^2 := by
  rw [recovery_gap L hd,norm_mulL2]
  have z := pow_le_pow_left₀ (norm_nonneg _)
    ((weight_mul _).trans (cut_mul hd (rescale d⁻¹ L.w))) 2
  rw [stretch_norm hd,mul_pow,Real.sq_sqrt hd.le] at z
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg d)]

def remainderSize (m : ℝ → ℝ) (d : ℝ) :=
  √d * ‖mulL m (H1.toL2 (damp d L.p L.g))‖

theorem rem_small : Tendsto (remainderSize L weight) (𝓝[>] 0) (𝓝 0) :=
  damp_weight_small weight_smooth.bm (fun _ h => (weight_bound h).trans (by norm_num))
    (fun _ h => (weight_tail h).trans (by norm_num)) _ _

theorem remD_small : Tendsto (remainderSize L slope) (𝓝[>] 0) (𝓝 0) :=
  damp_weight_small weight_smooth.bm' (fun _ h => slope_uniform h)
    (fun _ h => slope_tail h) _ _

theorem correction_norm (hd : 0 < d) :
    ‖H1.toL2 (correction L d)‖ = √d * remainderSize L weight d := by
  rw [correction,map_smul,mulH_toL2,norm_smul,Complex.norm_real,Real.norm_of_nonneg hd.le,
    remainderSize,← mul_assoc,Real.mul_self_sqrt hd.le]

theorem correction_deriv (hd : 0 < d) :
    ‖H1.d (correction L d)‖ ≤
      √d*(remainderSize L slope d + d*remainderSize L weight d + ‖L.g‖) := by
  let u := damp d L.p L.g
  have a : ‖mulL weight (H1.d u)‖ ≤ d * ‖mulL weight (H1.toL2 u)‖ + d⁻¹*(√d*‖L.g‖) := by
    unfold u
    rw [damp_d hd,map_add,map_smul,map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_neg,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (((weight_mul _).trans (cut_mul hd _)).trans_eq (stretch_norm hd _)) (by positivity))
  rw [correction,map_smul,mulH_dL2,norm_smul,Complex.norm_real,Real.norm_of_nonneg hd.le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl a)) hd.le).trans ?_
  unfold remainderSize u
  simp only [mul_add,← mul_assoc,mul_inv_cancel₀ hd.ne',Real.mul_self_sqrt hd.le,one_mul]
  linarith [congrArg (fun r => r*d*‖mulL weight (H1.toL2 (damp d L.p L.g))‖)
    (Real.mul_self_sqrt hd.le)]

theorem cut_diff (hd : 0 < d) {x : ℝ} (hx : 0 < x) : |cut d x - 1| ≤ d*x := by
  rw [abs_of_nonpos (sub_nonpos.mpr (cut_le hd hx.le))]
  unfold cut; linarith [Real.add_one_le_exp (-(d*x))]

theorem outer_deriv (hd : 0 < d) :
    ‖H1.d (outerCut d-profile)‖ ≤ 11*d*‖H1.toL2 profile‖ := by
  apply L2.norm_le_of_ae (by positivity)
  rw [outerCut,dif_pos hd,map_sub]
  filter_upwards [Lp.coeFn_sub (H1.d (mulH (cut_smooth hd) profile)) (H1.d profile),
    mulH_d (cut_smooth hd) profile,H1.ae_eq profile,H1.ae_eq slopeProfile,ae_μp_pos]
    with x a b c e hx
  rw [profile_d] at e
  rw [a,Pi.sub_apply,b,e,c,profile_f hx.le,slopeProfile_f hx.le]
  rw [show ((-d*cut d x:ℝ):ℂ)*G x+(cut d x:ℂ)*deriv G x-deriv G x =
    ((-d*cut d x*G x+(cut d x-1)*deriv G x:ℝ):ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_of_nonneg (G_pos hx).le]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hd,abs_of_pos (cut_pos _ _),
    abs_of_pos (G_pos hx)]
  linarith only [mul_le_mul_of_nonneg_right (cut_diff hd hx) (abs_nonneg (deriv G x)),
    mul_le_mul_of_nonneg_left (dG_weight hx.le) hd.le,
    mul_le_mul_of_nonneg_left (cut_le hd hx.le) (mul_pos hd (G_pos hx)).le]

theorem mass_trial (hd : 0 < d) :
    ‖H1.toL2 (recovery L d)‖ ≤ ‖H1.toL2 profile‖ + √d * remainderSize L weight d := by
  rw [recovery,outerCut,dif_pos hd,map_add,← correction_norm L hd,mulH_toL2]
  exact (norm_add_le _ _).trans (add_le_add (cut_mul hd _) le_rfl)

def gradMajor (d : ℝ) := 11*√d*‖H1.toL2 profile‖ +
    (remainderSize L slope d + d*remainderSize L weight d + ‖L.g‖)

theorem gradient_trial (hd : 0 < d) :
    ‖H1.d (recovery L d-profile)‖^2 ≤ d*(gradMajor L d)^2 := by
  have a : recovery L d-profile = outerCut d-profile + correction L d := by unfold recovery; abel
  rw [a,map_add]
  have b := (norm_add_le _ _).trans (add_le_add (outer_deriv hd) (correction_deriv L hd))
  have z : ‖H1.d (outerCut d-profile)+H1.d (correction L d)‖ ≤ √d*gradMajor L d := by
    unfold gradMajor
    linarith only [b,congrArg (fun r => 11*r*‖H1.toL2 profile‖) (Real.sq_sqrt hd.le)]
  exact (pow_le_pow_left₀ (norm_nonneg _) z 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hd.le])

end Stagnation.Grow
