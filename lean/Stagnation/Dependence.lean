import Stagnation.Mild

/-! Dependence on bounded perturbations, in the operator norm from initial
data to continuous paths on a compact time interval. -/
open MeasureTheory Set Filter Topology Tearing Tearing.Par
noncomputable section
namespace Stagnation.Propagator
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (U : Propagator X) {T : ℝ} (hT : 0 < T) {L K : ℝ → X →L[ℂ] X}
  (hL : Continuous L) (hK : Continuous K)

theorem V_split (l : ℝ) (y z : Cc T X) :
    U.V hT L hL l y - U.V hT K hK l z =
    U.V hT L hL l (y-z) + U.V hT (L-K) (hL.sub hK) l z := by
  rw [show y = (y-z)+z from (sub_add_cancel _ _).symm] -- only in the first argument
  rw [add_sub_cancel_right, U.V_add,add_sub_assoc]
  congr 1
  ext t
  have c : ∀ A : ℝ → X →L[ℂ] X, Continuous A →
      IntervalIntegrable (U.integrand hT A l z t) volume 0 t := fun A hA =>
    ((U.kernel_cont hT A hA l z).comp
      ((continuous_const (y := t.val)).prodMk continuous_id)).intervalIntegrable 0 t
  simp only [V,ContinuousMap.coe_mk,ContinuousMap.sub_apply]
  rw [← intervalIntegral.integral_sub (c L hL) (c K hK)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [integrand,Pi.sub_apply,sub_apply,map_sub,smul_sub]

theorem finite_bound {m d : ℝ} (hm : 0 < m) (hd : 0 ≤ d)
    (lm : ∀ t ∈ Icc 0 T, ‖L t‖ ≤ m)
    (ld : ∀ t ∈ Icc 0 T, ‖L t-K t‖ ≤ d) :
    ‖U.finite L hL hT - U.finite K hK hT‖ ≤
      (‖weight (X := X) (T := T) (2*m)‖ * (2/(2*m)) *
        ‖(weight (-(2*m))).comp (U.finite K hK hT)‖) * d := by
  let l := 2*m
  have hl : 0 < l := by unfold l; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := U.finite L hL hT x
  let z := U.finite K hK hT x
  let a := weight (-l) y
  let b := weight (-l) z
  have e : a-b = U.V hT L hL l (a-b) + U.V hT (L-K) (hL.sub hK) l b := by
    rw [← U.V_split hT hL hK]
    have u := (U.weighted_iff hT L hL l x y).mp ((U.finite_spec L hL hT x y).mpr rfl)
    have v := (U.weighted_iff hT K hK l x z).mp ((U.finite_spec K hK hT x z).mpr rfl)
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      change weight (-l) y + U.V hT K hK l (weight (-l) z) =
        U.V hT L hL l (weight (-l) y) + weight (-l) z
      nth_rw 1 [u]
      rw [add_comm (U.V _ L _ _ _),add_assoc,add_comm (U.V _ L _ _ _)]
      rw [← add_assoc,← v])
  have le1 := U.V_bound hT L hL hm.le hl lm (a-b)
  have le2 := U.V_bound hT (L-K) (hL.sub hK) hd hl ld b
  have r : ‖a-b‖ ≤ 2*(d/l*‖b‖) := by
    have t := (congrArg norm e).le.trans (norm_add_le_of_le le1 le2)
    have p : m/l = 1/2 := by unfold l; field_simp
    rw [p] at t; linarith
  have h : y-z = weight l (a-b) := by
    unfold a b; rw [map_sub,weight_cancel,weight_cancel]
  change ‖y-z‖ ≤ _
  rw [h]
  refine ((weight l).le_opNorm (a-b)).trans (le_trans
    (mul_le_mul_of_nonneg_left r (norm_nonneg _)) ?_)
  have bb : ‖b‖ ≤ ‖(weight (-l)).comp (U.finite K hK hT)‖ * ‖x‖ :=
    ((weight (-l)).comp (U.finite K hK hT)).le_opNorm x
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left bb (div_nonneg hd hl.le)) (by norm_num : (0:ℝ) ≤ 2))
    (norm_nonneg (weight (X := X) (T := T) l))).trans_eq ?_
  unfold l; ring

theorem finite_cont {Z : Type*} [TopologicalSpace Z] (L : Z → ℝ → X →L[ℂ] X)
    (h : ∀ z, Continuous (L z)) (joint : Continuous (Function.uncurry L)) :
    Continuous (fun z => U.finite (L z) (h z) hT) := by
  let g : Z → Cc T (X →L[ℂ] X) := fun z =>
    ⟨fun t => L z t, (h z).comp continuous_subtype_val⟩
  have c : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _
    (joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  apply continuous_iff_continuousAt.mpr
  intro z
  let M := ‖g z‖ + 1
  have hp : 0 < M := by unfold M; positivity
  have ed : Tendsto (fun y => ‖g y-g z‖) (𝓝 z) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ((c.tendsto z).sub_const (g z)).norm
  have ev : ∀ᶠ y in 𝓝 z, ‖g y‖ ≤ M :=
    ((c.norm.tendsto z).eventually (gt_mem_nhds (show ‖g z‖ < M by unfold M; linarith))).mono
      fun _ a => a.le
  let A := ‖weight (X := X) (T := T) (2*M)‖ * (2/(2*M)) *
    ‖(weight (-(2*M))).comp (U.finite (L z) (h z) hT)‖
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (g := fun y => A * ‖g y-g z‖)
    (by simpa using ed.const_mul A)
  filter_upwards [ev] with y hy
  exact U.finite_bound hT (h y) (h z) hp (norm_nonneg _)
    (fun t ht => ((g y).norm_coe_le_norm ⟨t,ht⟩).trans hy)
    (fun t ht => (g y-g z).norm_coe_le_norm ⟨t,ht⟩)

end Stagnation.Propagator
