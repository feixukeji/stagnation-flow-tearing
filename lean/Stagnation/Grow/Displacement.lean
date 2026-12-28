import Stagnation.Grow.Damping

/-! The displacement in the recovery trial is exp(-d x) v(x/d).
All estimates are one-sided; consequently we can use contraction
of multiplication by the exponential even for the highest derivative. -/
open Set Filter Topology Tearing MeasureTheory
noncomputable section
namespace Stagnation.Grow
variable {P d k : ℝ} (L : Layer P)

def vconst := 1+‖L.p‖+‖L.g‖+‖L.q‖

theorem vconst_pos : 0 < vconst L := by unfold vconst; positivity

theorem v_bound : ∀ᵐ x ∂μp, ‖prim L.q x‖ ≤ vconst L + ‖L.w x‖ := by
  filter_upwards [ae_μp_pos,L.flux] with x hx e
  rcases le_total x 1 with t|t
  · refine (prim_bound L.q hx.le).trans ?_
    have v : √x ≤ 1 := Real.sqrt_le_one.mpr t
    unfold vconst
    linarith [mul_le_of_le_one_left (norm_nonneg L.q) v,norm_nonneg L.p,norm_nonneg L.g,
      norm_nonneg (L.w x)]
  have a : (x:ℂ) * prim L.q x = L.p + x + prim L.g x - L.w x := by rw [e]; ring
  have b := (norm_sub_le (L.p+x+prim L.g x) (L.w x)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  rw [← a,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.le] at b
  have s : √x ≤ x := Real.sqrt_le_iff.mpr ⟨hx.le,by nlinarith⟩
  have w := norm_add_le L.p (x:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hx.le] at w
  apply le_of_mul_le_mul_left _ hx
  unfold vconst
  linarith only [b,w,prim_bound L.g hx.le,
    mul_le_mul_of_nonneg_right s (norm_nonneg L.g),mul_le_mul_of_nonneg_right t (norm_nonneg L.p),
    mul_nonneg hx.le (norm_nonneg L.q),mul_le_mul_of_nonneg_right t (norm_nonneg (L.w x))]

def displacement (d : ℝ) := damp d 0 L.q
theorem disp_mem (hd : 0 < d) : displacement L d ∈ H10 := damp_zero hd _ _

def vsize := vconst L + ‖L.w‖
theorem vsize_pos : 0 < vsize L := add_pos_of_pos_of_nonneg (vconst_pos L) (norm_nonneg _)

theorem disp_mass (hd : 0 < d) (hd' : d ≤ 1) :
    √d * ‖H1.toL2 (displacement L d)‖ ≤ vsize L := by
  have c := (vconst_pos L).le
  have m : ‖H1.toL2 (displacement L d)‖ ≤
      vconst L * ‖H1.toL2 (H1.expE hd)‖ + ‖rescale d⁻¹ L.w‖ := by
    apply L2.norm_le_add c
    filter_upwards [ae_μp_pos,H1.ae_eq (displacement L d),H1.ae_eq (H1.expE hd),
      rescale_ae (inv_pos.mpr hd) L.w,Measure.QuasiMeasurePreserving.ae
        (dilation_null (inv_pos.mpr hd)) (v_bound L)] with x hx he hf g b
    rw [he,displacement,damp_f hd _ _ hx.le,raw,zero_add,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (cut_pos _ _).le,hf,H1.expE_f _ hx.le,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,g,inv_mul_eq_div]
    rw [inv_mul_eq_div] at b
    change _ ≤ vconst L * cut d x + _
    linarith only [mul_le_mul_of_nonneg_left b (cut_pos d x).le,
      mul_le_of_le_one_left (norm_nonneg (L.w (x/d))) (cut_le hd hx.le)]
  have h : √d * ‖H1.toL2 (H1.expE hd)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt hd.le,exp_mass]
    field_simp; linarith
  rw [stretch_norm hd] at m
  unfold vsize
  linarith only [mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg d),
    mul_le_mul_of_nonneg_left h c,mul_le_of_le_one_left (norm_nonneg L.w) hd',
    congrArg (fun x => x * ‖L.w‖) (Real.sq_sqrt hd.le)]

def vder (d : ℝ) := d*vsize L + ‖L.q‖

theorem disp_deriv (hd : 0 < d) (hd' : d ≤ 1) :
    √d*‖H1.d (displacement L d)‖ ≤ vder L d := by
  have h := cut_mul hd (rescale d⁻¹ L.q)
  rw [stretch_norm hd] at h
  have a := disp_mass L hd hd'
  unfold displacement at *
  rw [damp_d hd]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [norm_smul,norm_smul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (by positivity),mul_add]
  apply add_le_add
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left a hd.le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_pos.mpr hd).le)
    (Real.sqrt_nonneg _)).trans (le_of_eq (by field_simp; rw [Real.sq_sqrt hd.le]))

def vtrial (d : ℝ) (c : ℂ) :=
  (-d:ℂ) • displacement L d + ((d⁻¹:ℝ):ℂ) • damp d c L.r

theorem damp_q (hd : 0 < d) {c : ℂ} (h : ∀ᵐ x ∂μp, L.q x = c + prim L.r x) :
    H1.toL2 (damp d c L.r) = mulL (cut d) (rescale d⁻¹ L.q) := by
  apply Lp.ext
  filter_upwards [H1.ae_eq (damp d c L.r),mulL_ae (cut_smooth hd).bm (rescale d⁻¹ L.q),
    rescale_ae (inv_pos.mpr hd) L.q,Measure.QuasiMeasurePreserving.ae
      (dilation_null (inv_pos.mpr hd)) h,ae_μp_pos] with x a b e f hx
  rw [a,damp_f hd _ _ hx.le,b,e,f,inv_mul_eq_div]; rfl

theorem vtrial_eq (hd : 0 < d) {c : ℂ} (h : ∀ᵐ x ∂μp, L.q x = c + prim L.r x) :
    H1.toL2 (vtrial L d c) = H1.d (displacement L d) := by
  rw [vtrial,map_add,map_smul,map_smul,damp_q L hd h,displacement,damp_d hd]

def vsecond (d : ℝ) := d^2*vder L d + d^2*‖L.q‖ + ‖L.r‖

theorem disp_second (hd : 0 < d) (hd' : d ≤ 1) {c : ℂ}
    (h : ∀ᵐ x ∂μp, L.q x = c + prim L.r x) :
    d*√d*‖H1.d (vtrial L d c)‖ ≤ vsecond L d := by
  rw [vtrial,map_add,map_smul,map_smul,damp_d hd,damp_q L hd h]
  let V := fun g => mulL (cut d) (rescale d⁻¹ g)
  have v (g : L2) : ‖V g‖ ≤ √d*‖g‖ := (cut_mul hd _).trans_eq (stretch_norm hd _)
  have a := disp_deriv L hd hd'
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ d*√d)).trans ?_
  rw [norm_smul,norm_smul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (by positivity),mul_add]
  unfold vsecond
  rw [add_assoc]
  refine add_le_add (by linarith [mul_le_mul_of_nonneg_left a (sq_nonneg d)]) ?_
  rw [← mul_assoc,show d*√d*d⁻¹ = √d by field_simp]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [norm_smul,norm_smul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (v L.q) hd.le)
    (mul_le_mul_of_nonneg_left (v L.r) (inv_pos.mpr hd).le)) (Real.sqrt_nonneg _))
  field_simp
  linarith [congrArg (fun x => x * (d^2*‖L.q‖ + ‖L.r‖)) (Real.sq_sqrt hd.le)]

def viscMajor (d k : ℝ) := d*k^2*vsize L + vsecond L d
def inertialMajor (d k : ℝ) := (vder L d)^2 + k^2*(vsize L)^2

theorem vel_cost (hd : 0 < d) (hd' : d ≤ 1) (k : ℝ) :
    d*nk2 k (displacement L d) ≤ inertialMajor L d k := by
  have a := pow_le_pow_left₀ (by positivity) (disp_deriv L hd hd') 2
  have b := pow_le_pow_left₀ (by positivity) (disp_mass L hd hd') 2
  rw [mul_pow,Real.sq_sqrt hd.le] at a b
  unfold nk2 inertialMajor; linarith [mul_le_mul_of_nonneg_left b (sq_nonneg k)]

theorem visc_cost (hd : 0 < d) (hd' : d ≤ 1) (k : ℝ) {c : ℂ}
    (h : ∀ᵐ x ∂μp, L.q x = c + prim L.r x) :
    d^3*‖(k:ℂ)^2 • H1.toL2 (displacement L d) - H1.d (vtrial L d c)‖^2 ≤
      viscMajor L d k ^ 2 := by
  have s : (d*√d)^2 = d^3 := by rw [mul_pow,Real.sq_sqrt hd.le]; ring
  rw [← s,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ d*√d)).trans ?_
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_add]
  have a := mul_le_mul_of_nonneg_left (disp_mass L hd hd') (by positivity : 0 ≤ d*k^2)
  unfold viscMajor
  exact add_le_add (by linarith) (disp_second L hd hd' h)

end Stagnation.Grow
