import MathlibImports
import Stagnation.Mild

/-! Differentiation of the mild equation after applying the mass operator.
Uniqueness holds in the energy class, with no assumption of H³ data. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Comoving

variable (X : Submodule ℂ H1) [CompleteSpace X]
variable {ν : ℝ}

def forced (ν : ℝ) (x : X) (f : ℝ → X) (t : ℝ) : X :=
  (heat X ν).E t x + ∫ s in (0:ℝ)..t, (heat X ν).E (t-s) (f s)

theorem forced_cont (ν : ℝ) (x : X) {f : ℝ → X} (hf : Continuous f) :
    Continuous (forced X ν x f) := by
  have c : Continuous (Function.uncurry fun t s : ℝ => (heat X ν).E (t-s) (f s)) :=
    (heat X ν).joint.comp ((continuous_fst.sub continuous_snd).prodMk (hf.comp continuous_snd))
  exact ((heat X ν).strong x).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c continuous_id)

theorem forced_zero (ν : ℝ) (x : X) (f : ℝ → X) : forced X ν x f 0 = x := by
  simp [forced,(heat X ν).init]

theorem forced_eq (hv : 0 < ν) (x : X) (f : ℝ → X) {t : ℝ} (ht : 0 < t) :
    forced X ν x f t = Sg (mass X) ν t x + vh (mass X) ν f t := by
  rw [forced,show (heat X ν).E t = Sg (mass X) ν t by
    simp only [heat,heatMap, if_pos (And.intro hv ht)]]
  congr 1
  apply intervalIntegral.integral_congr_ae
  have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
  filter_upwards [h0] with s hs h
  rw [uIoc_of_le ht.le] at h
  have l := sub_pos.mpr (lt_of_le_of_ne h.2 hs)
  simp [heat,heatMap,hv,l]

theorem mass_forced (hv : 0 < ν) (x : X) {f : ℝ → X} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) :
    mass X (forced X ν x f t) = Eg (mass X) ν t x +
      ∫ s in (0:ℝ)..t, Eg (mass X) ν (t-s) (f s) := by
  rw [forced_eq X hv x f ht, map_add, Eg_eq (mass_pos X) hv ht]
  change _ + _ = mass X (Sg (mass X) ν t x) + _
  congr 1
  unfold vh
  erw [← (mass X).intervalIntegral_comp_comm (Sg_int (mass_pos X) hv hf t 0 t)]
  apply intervalIntegral.integral_congr_ae
  have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
  filter_upwards [h0] with s hs h
  rw [uIoc_of_le ht.le] at h
  rw [Eg_eq (mass_pos X) hv (sub_pos.mpr (lt_of_le_of_ne h.2 hs))]
  rfl

set_option synthInstance.maxHeartbeats 110000 in
set_option maxHeartbeats 500000 in
theorem forced_deriv (hv : 0 ≤ ν) (x : X) {f : ℝ → X} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => mass X (forced X ν x f r))
      (mass X (f t) - ν • forced X ν x f t) t := by
  rcases hv.eq_or_lt with rfl|hv
  · have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
    have d := hd_clm (hasDerivAt_const t (mass X)) (h.const_add x)
    simp only [map_zero,zero_apply,zero_add] at d
    simp only [forced,heat_zero,zero_smul,sub_zero]; exact d
  have d := (hd_clm (Eg_deriv (mass_pos X) hv ht) (hasDerivAt_const t x)).fun_add
    (Phi_deriv (mass_pos X) hv hf t)
  refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs using mass_forced X hv x hf hs
  rw [forced_eq X hv x f ht]
  simp only [map_zero,add_zero,neg_apply,smul_apply,smul_add]
  change -(ν • Sg (mass X) ν t x) + (mass X (f t) - ν • vh (mass X) ν f t) = _
  abel

theorem homogeneous_zero (hv : 0 ≤ ν) {z : ℝ → X} (hz : ContinuousOn z (Ici 0))
    (h0 : z 0 = 0) (d : ∀ t > 0, HasDerivAt (fun t => mass X (z t)) (-(ν • z t)) t)
    {t : ℝ} (ht : 0 ≤ t) : z t = 0 := by
  letI := InnerProductSpace.rclikeToReal ℂ X
  let u := fun t => ‖mass X (z t)‖^2
  have a : AntitoneOn u (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (((mass X).continuous.comp_continuousOn hz).norm.pow 2) ?_ ?_
    · rw [interior_Ici]
      exact fun r hr => (d r hr).norm_sq.differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro r hr
    have de : HasDerivAt u (2 * ⟪mass X (z r),-(ν • z r)⟫_ℝ) r := (d r hr).norm_sq
    erw [de.deriv,inner_neg_right,real_inner_smul_right]
    have p : 0 ≤ ⟪mass X (z r),z r⟫_ℝ := by
      change 0 ≤ (⟪mass X (z r),z r⟫_ℂ).re
      rw [mass,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq_to_K]
      change 0 ≤ ((‖val X (z r)‖:ℂ)^2).re
      rw [← Complex.ofReal_pow,Complex.ofReal_re]; exact sq_nonneg _
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (mul_nonneg hv p))
  have e := a (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [u,h0,map_zero,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at e
  apply mass_inj X
  rw [map_zero]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm e (sq_nonneg _)))

theorem forced_iff (hv : 0 ≤ ν) (x : X) {f : ℝ → X} (hf : Continuous f)
    {y : ℝ → X} (hy : ContinuousOn y (Ici 0)) (h0 : y 0 = x) :
    (∀ t > 0, HasDerivAt (fun r => mass X (y r)) (mass X (f t) - ν • y t) t) ↔
    ∀ t ≥ 0, y t = forced X ν x f t := by
  constructor
  · intro h t ht
    apply sub_eq_zero.mp
    apply homogeneous_zero X hv (hy.sub (forced_cont X ν x hf).continuousOn)
      (by simp [h0,forced_zero]) _ ht
    intro s hs
    simp only [Pi.sub_apply,map_sub]
    exact ((h s hs).fun_sub (forced_deriv X hv x hf hs)).congr_deriv (by rw [smul_sub]; abel)
  intro h t ht
  rw [h t ht.le]
  refine (forced_deriv X hv x hf ht).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs using congrArg _ (h s (le_of_lt hs))

end Stagnation.Comoving
