import Stagnation.Boundary

/-! Small mixed mass term in the outer form. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation

def tail (g : L2) (R : ℝ) :=
  √(∫ x in Ioi (0:ℝ), (Ioi R).indicator (fun t => ‖g t‖^2) x)

theorem tail_zero (g : L2) : Tendsto (tail g) atTop (𝓝 0) := by
  let f := fun x => ‖g x‖^2
  have i : Integrable f μp := (L2.memLp g).norm.integrable_sq
  have e : Tendsto (fun r : ℝ => ∫ x, (Ioi r).indicator f x ∂μp) atTop
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μp)) := by
    apply tendsto_integral_filter_of_dominated_convergence f
    · exact Eventually.of_forall fun r => i.aestronglyMeasurable.indicator measurableSet_Ioi
    · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
      by_cases h : x ∈ Ioi r
      · rw [indicator_of_mem h,Real.norm_of_nonneg (sq_nonneg _)]
      rw [indicator_of_notMem h,norm_zero]; exact sq_nonneg _
    · exact i
    exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((eventually_ge_atTop x).mono fun r hr => (indicator_of_notMem (not_lt.mpr hr) f).symm)
  rw [integral_zero] at e
  have z := e.sqrt
  rw [Real.sqrt_zero] at z
  exact z

theorem mixed_split (g : L2) {R : ℝ} (hR : 0 < R) (u : H10) :
    ‖⟪H1.toL2 (u:H1),g⟫_ℂ‖ ≤ R*‖H1.d u‖*‖g‖ + ‖H1.toL2 u‖*tail g R := by
  let v := H1.toL2 u
  let mg := (L2.memLp g).indicator (measurableSet_Ioi (a := R)).nullMeasurableSet
  let mv := (L2.memLp v).indicator (measurableSet_Ioc (a := (0:ℝ)) (b := R)).nullMeasurableSet
  let h : L2 := mg.toLp _
  let w : L2 := mv.toLp _
  have e : ⟪v,g⟫_ℂ = ⟪w,g⟫_ℂ + ⟪v,h⟫_ℂ := by
    erw [L2.inner_eq,L2.inner_eq,L2.inner_eq,← integral_add
      ((L2.memLp g).integrable_mul (H1.memLp_conj (L2.memLp w)))
      ((L2.memLp h).integrable_mul (H1.memLp_conj (L2.memLp v)))]
    apply integral_congr_ae
    filter_upwards [mg.coeFn_toLp,mv.coeFn_toLp,ae_μp_pos] with x a b hx
    simp only [Pi.mul_apply]
    rw [show h x = _ from a,show w x = _ from b]
    rcases le_or_gt x R with k|k
    · simp [hx,k,not_lt.mpr k]
    simp [k,not_le.mpr k]
  have a : ‖h‖ ≤ tail g R := by
    apply Real.le_sqrt_of_sq_le
    rw [L2.norm_sq]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [mg.coeFn_toLp] with x hm
    rw [show h x = _ from hm]
    by_cases k : x ∈ Ioi R <;> simp [k]
  have b : ‖w‖ ≤ R*‖H1.d u‖ := by
    have bound : ∀ x ∈ Ioc (0:ℝ) R, ‖H1.f u x‖^2 ≤ R*‖H1.d u‖^2 := by
      intro x hx
      have z := H1.f_sub_zero_le u hx.1.le
      rw [mem_H10.mp u.2,sub_zero] at z
      have k := pow_le_pow_left₀ (norm_nonneg _) z 2
      rw [mul_pow,Real.sq_sqrt hx.1.le] at k
      exact k.trans (mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _))
    apply le_of_sq_le_sq _ (by positivity)
    rw [L2.norm_sq]
    have eq : (∫ x in Ioi (0:ℝ), ‖w x‖^2) = ∫ x in Ioc (0:ℝ) R, ‖H1.f u x‖^2 := by
      rw [← inter_eq_self_of_subset_right (Ioc_sub (x := R)), ← setIntegral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards [mv.coeFn_toLp,H1.ae_eq (u:H1)] with x hx h
      rw [show w x = _ from hx]
      by_cases k : x ∈ Ioc (0:ℝ) R <;> simp [k,v,h]
    rw [eq,← intervalIntegral.integral_of_le hR.le]
    have f := intervalIntegral.integral_mono_on hR.le
      ((show Continuous (fun x => ‖H1.f u x‖^2) from (H1.f_continuous (u:H1)).norm.pow 2).intervalIntegrable 0 R (μ := volume))
      (intervalIntegrable_const (c := R*‖H1.d u‖^2)) (fun x hx => by
        rcases hx.1.eq_or_lt with h|h
        · rw [← h,mem_H10.mp u.2,norm_zero,zero_pow (by decide : 2 ≠ 0)]; positivity
        exact bound x ⟨h,hx.2⟩)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at f
    linarith
  change ‖⟪v,g⟫_ℂ‖ ≤ _
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))) ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left a (norm_nonneg _))))

theorem mixed_mass {ε : ℝ} (he : 0 < ε) :
    ∃ k₀ > 0, ∀ k : ℝ, 0 < k → k ≤ k₀ → ∀ u : H10,
      k^2 * ‖⟪H1.toL2 (u:H1),H1.toL2 profile⟫_ℂ‖ ≤ ε*k*√(nk2 k u) := by
  obtain ⟨R,hr,hR⟩ := ((eventually_gt_atTop 0).and
    ((tail_zero (H1.toL2 profile)).eventually (gt_mem_nhds (half_pos he)))).exists
  have p : 0 < ‖H1.toL2 profile‖ := by
    have := J_pos
    rw [← profile_norm] at this; exact lt_of_le_of_ne (norm_nonneg _) fun e => by
      rw [← e] at this; norm_num at this
  refine ⟨(ε/2)/(R*‖H1.toL2 profile‖),by positivity,fun k hk h u => ?_⟩
  have d : ‖H1.d u‖ ≤ √(nk2 k u) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have m : k*‖H1.toL2 u‖ ≤ √(nk2 k u) := by
    apply Real.le_sqrt_of_sq_le; rw [mul_pow]; exact le_add_of_nonneg_left (sq_nonneg _)
  have a := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp h) (norm_nonneg (H1.d u))
  have b := mul_le_mul_of_nonneg_left (add_le_add d m) (show 0 ≤ ε/2 by positivity)
  have e := (mixed_split (H1.toL2 profile) hr u).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR.le (norm_nonneg _)))
  rw [sq,mul_assoc, mul_comm ε, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  linarith [mul_le_mul_of_nonneg_left e hk.le]

theorem weak_zero {v : ℝ → H1} {C : ℝ} (hc : 0 < C)
    (e : ∀ᶠ k in 𝓝[>] (0:ℝ), v k ∈ H10 ∧ ‖H1.toL2 (v k)‖ ≤ C)
    (d : Tendsto (fun k => ‖H1.d (v k)‖) (𝓝[>] 0) (𝓝 0)) (g : L2) :
    Tendsto (fun k => ⟪g,H1.toL2 (v k)⟫_ℂ) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨R,hr,hR⟩ := ((eventually_gt_atTop 0).and
    ((tail_zero g).eventually (gt_mem_nhds (show 0 < ε/2/C by positivity)))).exists
  have t := (d.const_mul R).mul_const ‖g‖
  rw [mul_zero,zero_mul] at t
  filter_upwards [e,t.eventually (gt_mem_nhds (half_pos he))] with k hk h
  rw [dist_zero_right,norm_inner_symm]
  refine (mixed_split g hr ⟨v k,hk.1⟩).trans_lt ?_
  have a : 0 ≤ tail g R := Real.sqrt_nonneg _
  have b := (lt_div_iff₀ hc).mp hR
  simp only
  linarith [mul_le_mul_of_nonneg_right hk.2 a]

end Stagnation
