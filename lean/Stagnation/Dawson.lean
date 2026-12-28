import MathlibImports
import Stagnation.Potential

/-! Exact evaluation of J by Gaussian integration. In one factor of G²
substitute z = xu. The other factor is integrated using G' + xG = 1. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation
namespace Dawson

def b (u : ℝ) := (1-u^2)/2
def kernel (x u : ℝ) := x * G x * Real.exp (-(b u)*x^2)

theorem kernel_int {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioo (0:ℝ) 1, kernel x u = G x^2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le one_pos.le]
  have e : ∀ u, kernel x u = x*G x*Real.exp (-(x^2)/2)*Real.exp ((x*u)^2/2) := by
    intro u; rw [kernel,mul_assoc (x*G x),← Real.exp_add,b]; congr 2; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun z => Real.exp (z^2/2)) hx.ne',
    mul_zero,mul_one,smul_eq_mul]
  have z : Real.exp (-(x^2)/2) * (∫ z in (0:ℝ)..x, Real.exp (z^2/2)) = G x := rfl
  field_simp
  rw [neg_div] at z
  linear_combination G x * z

theorem integrable : Integrable (Function.uncurry kernel)
    (μp.prod (volume.restrict (Ioo 0 1))) := by
  have c : Continuous (Function.uncurry kernel) := by
    change Continuous (fun p : ℝ × ℝ => p.1 * G p.1 * Real.exp (-(b p.2)*p.1^2))
    unfold b; have := G_cont; fun_prop
  apply (integrable_prod_iff c.aestronglyMeasurable).mpr
  constructor
  · refine Eventually.of_forall fun x => ?_
    have d : Continuous (kernel x) := by unfold kernel b; fun_prop
    exact d.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply G_sq_integrable.congr
  refine ae_μp fun x hx => ?_
  simp only [Function.uncurry]
  rw [← kernel_int hx]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have := G_pos hx
  exact (Real.norm_of_nonneg (by unfold kernel; positivity : 0 ≤ kernel x u)).symm

def average (u : ℝ) := ∫ x in Ioi (0:ℝ), kernel x u

theorem average_int : (∫ u in Ioo (0:ℝ) 1, average u) = J := by
  have h := integral_integral_swap integrable
  exact h.symm.trans (integral_congr_ae (ae_μp fun x hx => kernel_int hx))

theorem average_integrable : IntegrableOn average (Ioo 0 1) := integrable.integral_prod_right

theorem b_pos {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : 0 < b u := by
  unfold b; nlinarith [hu.1,hu.2]

theorem gaussian_average {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    average u = √(Real.pi/b u)/2/(1+2*b u) := by
  have p := b_pos hu
  let g := fun x => Real.exp (-(b u)*x^2)
  let v := fun x => G x * g x
  let f := fun x => g x - (1+2*b u)*kernel x u
  have cg : Continuous g := by unfold g; fun_prop
  have ck : Continuous (fun x => kernel x u) := (continuous_id.mul G_cont).mul cg
  have cf : Continuous f := cg.sub (continuous_const.mul ck)
  have der : ∀ x, HasDerivAt v (f x) x := by
    intro x
    refine ((G_deriv x).fun_mul (((hd_sq x).const_mul (-(b u))).exp)).congr_deriv ?_
    unfold f g kernel; ring
  have i : Integrable g μp := (integrable_exp_neg_mul_sq p).integrableOn
  have j : Integrable (fun x => kernel x u) μp := by
    refine (i.const_mul 2).mono' ck.aestronglyMeasurable (ae_μp fun x hx => ?_)
    change ‖x*G x*g x‖ ≤ 2*g x
    have h : 0 < g x := Real.exp_pos _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_pos hx (G_pos hx)).le h.le)]
    exact mul_le_mul_of_nonneg_right (G_tail hx) h.le
  have l := intervalIntegral_tendsto_integral_Ioi 0 (f := f)
    (show Integrable f μp from i.sub (j.const_mul _)) tendsto_id
  have w : Tendsto v atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ G_vanish
    · filter_upwards [eventually_gt_atTop 0] with x hx using (mul_pos (G_pos hx) (Real.exp_pos _)).le
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_le_of_le_one_right (G_pos hx).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.le) (sq_nonneg x)))
  have h : (∫ x in Ioi (0:ℝ), f x) = 0 := by
    refine tendsto_nhds_unique l (w.congr fun x => ?_)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      (cf.intervalIntegrable _ _),show v 0 = 0 by simp [v],sub_zero]; rfl
  unfold f at h
  rw [integral_sub i (j.const_mul _),integral_const_mul] at h
  unfold g at h
  rw [integral_gaussian_Ioi] at h
  rw [average,eq_div_iff (by positivity)]
  linarith

def angle (u : ℝ) := Real.arctan (u / (2 * √(b u)))

theorem angle_deriv {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt angle (1/(√(b u)*(1+2*b u))) u := by
  have p := b_pos hu
  have d : HasDerivAt b (-u) u := by
    exact (((hd_sq u).const_sub 1).div_const 2).congr_deriv (by ring)
  have e := ((hasDerivAt_id' u).div ((d.sqrt p.ne').const_mul 2)
    (by have h := Real.sqrt_pos.mpr p; positivity)).arctan
  refine e.congr_deriv ?_
  have s := Real.sq_sqrt p.le
  have q : 2*b u + u^2 = 1 := by unfold b; ring
  simp only [Pi.div_apply]
  field_simp
  nlinarith [congrArg (fun x => x*b u) s,congrArg (fun x => x*b u) q]

theorem angle_limit : Tendsto angle (𝓝[<] 1) (𝓝 (Real.pi/2)) := by
  have d : Tendsto (fun x => 2*√(b x)) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have c : Continuous (fun x => 2*√(b x)) := by unfold b; fun_prop
      have t := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
      simpa [b] using t
    filter_upwards [Ioo_mem_nhdsLT one_pos] with x hx
    exact mem_Ioi.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (b_pos hx)))
  have e := Tendsto.pos_mul_atTop one_pos
    (show Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds)
    (tendsto_inv_nhdsGT_zero.comp d)
  unfold angle
  simpa only [Function.comp_def,div_eq_mul_inv] using (Real.tendsto_arctan_atTop.comp e).mono_right nhdsWithin_le_nhds

theorem average_primitive {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∫ u in (0:ℝ)..t, average u = √Real.pi/2 * angle t := by
  let p := fun x => √Real.pi/2 * angle x
  have c : ContinuousOn p (Icc 0 t) := by
    intro x hx
    have h : 0 < b x := by unfold b; nlinarith [hx.1,hx.2,ht.2]
    have d : ContinuousAt (fun v => 2*√(b v)) x := by unfold b; fun_prop
    exact (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
      (f := fun v => v/(2*√(b v))) (continuousAt_id.div d (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Real.sqrt_pos.mpr h).ne')))).continuousWithinAt
  have h : ∀ x ∈ Ioo (0:ℝ) t, HasDerivAt p (average x) x := by
    intro x hx
    have m : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht.2⟩
    refine ((angle_deriv m).const_mul (√Real.pi/2)).congr_deriv ?_
    rw [gaussian_average m,Real.sqrt_div Real.pi_pos.le]
    rw [one_div,mul_inv_rev]; ring
  have i : IntervalIntegrable average volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
      (average_integrable.mono_set fun x hx => ⟨hx.1,hx.2.trans_lt ht.2⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le c h i]
  simp [p,angle]

end Dawson
open Dawson

theorem J_formula : J = Real.pi ^ (3/2:ℝ) / 4 := by
  have i : IntervalIntegrable average volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le one_pos.le).mpr
      ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp average_integrable)
  have d := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  rw [uIcc_of_le one_pos.le] at d
  have t : Tendsto (fun x => ∫ u in (0:ℝ)..x, average u) (𝓝[<] 1) (𝓝 J) := by
    have e : J = ∫ x in (0:ℝ)..1, average x := by
      rw [← average_int,intervalIntegral.integral_of_le one_pos.le, integral_Ioc_eq_integral_Ioo]
    rw [e]
    exact (d 1 (right_mem_Icc.mpr one_pos.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT one_pos))
  have l : J = √Real.pi/2 * (Real.pi/2) := by
    apply tendsto_nhds_unique t
    refine (angle_limit.const_mul _).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with x hx using (average_primitive hx).symm
  rw [l,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add Real.pi_pos,Real.rpow_one,
    ← Real.sqrt_eq_rpow]; ring
end Stagnation
