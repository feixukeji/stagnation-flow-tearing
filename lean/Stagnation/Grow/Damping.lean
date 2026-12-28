import Stagnation.Grow.Rescale

/-! Exponential cutoff of a primitive on the stretched scale. -/
open Tearing MeasureTheory Set Filter Topology
noncomputable section
namespace Stagnation.Grow
variable {d : ℝ}

def cut (d x : ℝ) := Real.exp (-(d*x))

theorem cut_pos (d x : ℝ) : 0 < cut d x := Real.exp_pos _
theorem cut_le (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) : cut d x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le hx))
@[simp] theorem cut_zero (d : ℝ) : cut d 0 = 1 := by simp [cut]
theorem cut_cont (d : ℝ) : Continuous (cut d) := by unfold cut; fun_prop
theorem cut_smooth (hd : 0 < d) : C1b (cut d) (fun x => -d*cut d x) := by
  have c := cut_cont d
  have t : Continuous (fun x => -d*cut d x) := continuous_const.mul c
  have b (x : ℝ) (hx : 0 < x) : |cut d x| ≤ 1 := by
    rw [abs_of_pos (cut_pos _ _)]; exact cut_le hd hx.le
  refine ⟨BddM.of_continuous c ⟨1,b⟩,BddM.of_continuous t ⟨d,fun x hx => ?_⟩,
    c,t,fun x _ => ?_⟩
  · rw [abs_mul,abs_neg,abs_of_pos hd]; exact mul_le_of_le_one_right hd.le (b x hx)
  exact (hd_negmul d x).exp.congr_deriv (by unfold cut; ring)

theorem cut_mul (hd : 0 < d) (g : L2) : ‖mulL (cut d) g‖ ≤ ‖g‖ := by
  simpa using mulL_norm_le (cut_smooth hd).bm zero_le_one (fun x hx =>
    (abs_of_pos (cut_pos d x)).le.trans (cut_le hd hx.le)) g

theorem prim_bound (g : L2) {x : ℝ} (hx : 0 ≤ x) :
    ‖prim g x‖ ≤ √x*‖g‖ := by
  simpa only [prim_zero_right,sub_zero,← L2.norm_sq,Real.sqrt_sq (norm_nonneg _)]
    using norm_prim_sub_le (L2.memLp g) le_rfl hx

def raw (d : ℝ) (z : ℂ) (g : L2) (x : ℝ) := z + prim g (x/d)
theorem raw_cont (d : ℝ) (z : ℂ) (g : L2) : Continuous (raw d z g) :=
  continuous_const.add ((prim_continuous (L2.memLp g)).comp (continuous_id.div_const d))

theorem cut_raw_mem (hd : 0 < d) (z : ℂ) (g : L2) :
    MemLp (fun x => (cut d x:ℂ)*raw d z g x) 2 μp := by
  have h := half_pos hd
  have m := H1.f_memLp (H1.expE h)
  refine MemLp.of_le_mul (c := ‖z‖+2/d*‖g‖) m
    (((Complex.continuous_ofReal.comp (cut_cont d)).mul (raw_cont d z g)).aestronglyMeasurable)
    (ae_μp fun x hx => ?_)
  rw [H1.expE_f _ hx.le,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (cut_pos _ _).le,Real.norm_of_nonneg (Real.exp_pos _).le]
  have a : √(x/d) ≤ 2/d*Real.exp (d/2*x) := by
    have b : d*√(x/d) ≤ 2*(d/2*x+1) := by
      have v : (d*√(x/d))^2 = d*x := by rw [mul_pow,Real.sq_sqrt (by positivity)]; field_simp
      nlinarith [sq_nonneg (d*√(x/d)-1)]
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith [Real.add_one_le_exp (d/2*x)]
  have b := (norm_add_le z (prim g (x/d))).trans
    (add_le_add le_rfl ((prim_bound g (by positivity)).trans
      (mul_le_mul_of_nonneg_right a (norm_nonneg _))))
  refine (mul_le_mul_of_nonneg_left b (cut_pos _ _).le).trans ?_
  have e : cut d x * Real.exp (d/2*x) = Real.exp (-(d/2*x)) := by
    rw [cut,← Real.exp_add]; congr 1; ring
  have f : cut d x ≤ Real.exp (-(d/2*x)) := Real.exp_le_exp.mpr (by nlinarith)
  linarith only [mul_le_mul_of_nonneg_right f (norm_nonneg z),
    congrArg (fun a => 2/d*a*‖g‖) e]

theorem raw_prim (hd : 0 < d) (z : ℂ) (g : L2) {x : ℝ} (hx : 0 ≤ x) :
    raw d z g x = z + prim (((d⁻¹:ℝ):ℂ) • rescale d⁻¹ g : L2) x := by
  rw [prim_mulL2,rescale_prim (inv_pos.mpr hd) _ hx,inv_mul_eq_div]; rfl

theorem cut_raw_exists (hd : 0 < d) (z : ℂ) (g : L2) :
    ∃ u : H1, (∀ x ≥ 0, H1.f u x = cut d x * raw d z g x) ∧
      H1.d u = (-d:ℂ) • H1.toL2 u + ((d⁻¹:ℝ):ℂ) • mulL (cut d) (rescale d⁻¹ g) := by
  let m := cut d
  let n := fun x => -d*cut d x
  let f := raw d z g
  let q : L2 := ((d⁻¹:ℝ):ℂ) • rescale d⁻¹ g
  let w := fun x => (m x:ℂ)*f x
  let v := fun x => (n x:ℂ)*f x + (m x:ℂ)*q x
  have c := cut_smooth hd
  have cw : Continuous w :=
    (Complex.continuous_ofReal.comp c.cont).mul (raw_cont _ _ _)
  have mw : MemLp w 2 μp := cut_raw_mem hd z g
  have mv : MemLp v 2 μp := by
    have a : MemLp (fun x => (n x:ℂ)*f x) 2 μp := by
      refine (mw.const_mul (-d:ℂ)).ae_eq (Eventually.of_forall fun x => ?_)
      simp [n,w,m,mul_assoc]
    exact a.add (memLp_mul c.bm (L2.memLp _))
  have e (x : ℝ) (hx : 0 < x) : w x = w 0 + ∫ s in (0:ℝ)..x, v s := by
    have t := prim_mul (u := fun x => (n x:ℂ)) (v := q) hx.le
      ((Complex.continuous_ofReal.comp c.cont').intervalIntegrable _ _)
      (L2.intInt _ le_rfl hx.le) (m 0) z
    have a (y : ℝ) (hy : 0 ≤ y) : (m 0:ℂ) + ∫ s in (0:ℝ)..y, (n s:ℂ) = m y := by
      rw [intervalIntegral.integral_ofReal,← Complex.ofReal_add]; exact congrArg _ (c.eq_int hy).symm
    have b (y : ℝ) (hy : 0 ≤ y) : z + ∫ s in (0:ℝ)..y, q s = f y := by
      rw [← prim_of_nonneg _ hy]; exact (raw_prim hd z g hy).symm
    rw [a x hx.le,b x hx.le] at t
    have f0 : f 0 = z := by simp [f,raw,prim_zero_right]
    unfold w
    rw [t,f0]
    congr 1
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.le] at hy
    dsimp only; rw [a y hy.1,b y hy.1]
  let u := H1.mk w v mw mv e
  have uq : ∀ x ≥ 0, H1.f u x = w x := fun _ hx => H1.mk_f cw.continuousOn hx
  refine ⟨u,uq,?_⟩
  have de : (H1.d u : ℝ → ℂ) =ᵐ[μp] v := H1.mk_d
  rw [← map_smul (mulL (cut d))]
  apply Lp.ext
  filter_upwards [de,H1.ae_eq u,mulL_ae c.bm q,Lp.coeFn_smul (-d:ℂ) (H1.toL2 u),
    Lp.coeFn_add ((-d:ℂ) • H1.toL2 u) (mulL (cut d) q),ae_μp_pos] with x l b a s t hx
  change H1.d u x = ((-d:ℂ) • H1.toL2 u + mulL (cut d) q) x
  rw [l,t,Pi.add_apply,a,s,Pi.smul_apply,smul_eq_mul,b,uq _ hx.le]
  simp [w,v,n,m,mul_assoc]

def damp (d : ℝ) (z : ℂ) (g : L2) :=
  if h : 0 < d then (cut_raw_exists h z g).choose else 0
theorem damp_f (hd : 0 < d) (z : ℂ) (g : L2) {x : ℝ} (hx : 0 ≤ x) :
    H1.f (damp d z g) x = cut d x * raw d z g x := by
  rw [damp,dif_pos hd]; exact (cut_raw_exists hd z g).choose_spec.1 x hx
theorem damp_d (hd : 0 < d) (z : ℂ) (g : L2) :
    H1.d (damp d z g) = (-d:ℂ) • H1.toL2 (damp d z g) +
      ((d⁻¹:ℝ):ℂ) • mulL (cut d) (rescale d⁻¹ g) := by
  rw [damp,dif_pos hd]; exact (cut_raw_exists hd z g).choose_spec.2

theorem damp_zero (hd : 0 < d) (z : ℂ) (g : L2) : p (damp d z g) = z := by
  simp [p_apply,damp_f hd _ _ le_rfl,raw,prim_zero_right]

theorem stretch_norm (hd : 0 < d) (g : L2) :
    ‖rescale d⁻¹ g‖ = √d * ‖g‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (rescale d⁻¹ g)),rescale_sq (inv_pos.mpr hd),
    div_inv_eq_mul,mul_comm,Real.sqrt_mul hd.le,Real.sqrt_sq (norm_nonneg _)]

end Stagnation.Grow
