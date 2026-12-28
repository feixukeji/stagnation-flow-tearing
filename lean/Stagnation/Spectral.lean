import Stagnation.Direct

/-! Continuity of the direct integral and its operator norm. -/
open Set Filter Topology MeasureTheory Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Wave
variable {P S t : ℝ}

theorem spec_sq (u : SpectrumSpace) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μp := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) u u
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : (∫ x, ⟪u x,u x⟫_ℂ ∂μp) = ((∫ x, ‖u x‖^2 ∂μp : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [e] at h
  have h' := congrArg Complex.re h
  norm_cast at h'

def flow (hp : 0 ≤ P) (hs : 0 < S) (t : ℝ) : bundle S →L[ℂ] SpectrumSpace :=
  direct hp hs (le_max_right t 0)

theorem flow_pos (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) :
    flow hp hs t = direct hp hs ht := by
  have a : ∀ r, ∀ hr : 0 ≤ r, r = t → direct hp hs hr = direct hp hs ht := by
    rintro _ _ rfl; rfl
  exact a _ _ (max_eq_left ht)

theorem flow_cont (hp : 0 ≤ P) (hs : 0 < S) (u : bundle S) :
    Continuous (fun t => flow hp hs t u) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let F := fun t k => act P hs (le_max_right t 0) u k
  let B := cap S (max a 0 + 1)
  let g := fun t k => ‖F t k - F a k‖^2
  have l : Tendsto (fun t => ∫ k, g t k ∂μp) (𝓝 a) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μp)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k => (2*B)^2 * ‖u.val k‖^2) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t =>
        ((act_meas P hs (le_max_right t 0) u).sub (act_meas P hs (le_max_right a 0) u)).norm.pow 2
    · filter_upwards [gt_mem_nhds (show a < max a 0 + 1 by linarith [le_max_left a 0])] with t h
      filter_upwards [act_bound hp hs (le_max_right t 0) u,act_bound hp hs (le_max_right a 0) u]
        with k s r
      have p : max t 0 ≤ max a 0 + 1 := max_le h.le (by linarith [le_max_right a 0])
      have q : max a 0 ≤ max a 0 + 1 := by linarith
      have e : ‖F t k‖ ≤ B * ‖u.val k‖ := s.trans
        (mul_le_mul_of_nonneg_right (cap_mono S p) (norm_nonneg _))
      have d : ‖F a k‖ ≤ B * ‖u.val k‖ := r.trans
        (mul_le_mul_of_nonneg_right (cap_mono S q) (norm_nonneg _))
      unfold g
      rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by linarith)
    · exact (Lp.memLp u.val).norm.integrable_sq.const_mul _
    filter_upwards [act_ae hp hs u,ae_μp_pos] with k e hk
    obtain ⟨v,-,h⟩ := e
    have c : Continuous (fun t => F t k) := by
      have w := (wellposed hp hs hk v).1.2.1.comp_continuous
        (continuous_id.max (continuous_const (y := 0))) (fun x => mem_Ici.mpr (le_max_right x _))
      exact w.congr (fun t => (h _ (le_max_right t 0)).symm)
    simpa only [g,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      ((c.tendsto a).sub_const (F a k)).norm.pow 2
  rw [integral_zero] at l
  have r := l.sqrt
  rw [Real.sqrt_zero] at r
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine r.congr fun t => ?_
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),spec_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (flow hp hs t u) (flow hp hs a u),
    output_ae hp hs (le_max_right t 0) u,output_ae hp hs (le_max_right a 0) u] with k e h j
  rw [e,Pi.sub_apply]
  change g t k = ‖output hp hs _ u k - output hp hs _ u k‖^2
  rw [h,j]

theorem direct_le_of_gain (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) {d : ℝ}
    (hd : 0 ≤ d) (h : ∀ k > 0, gain P S k t ≤ d) : ‖direct hp hs ht‖ ≤ d := by
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro u
  change _ ≤ d * ‖u.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [direct_ae hp hs ht u,ae_μp_pos] with k a hk
  obtain ⟨v,e,b⟩ := a
  rw [← e,b,embed_norm]
  exact (evolution P S k t).le_of_opNorm_le (h k hk) v

end Stagnation.Wave
