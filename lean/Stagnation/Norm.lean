import Stagnation.Spectral

/-! A compact frequency packet witnesses every strict violation of an
operator-norm upper bound at a positive frequency. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation.Wave

variable {P S t k : ℝ}

def raw (S : ℝ) (u : H1R × H1R) (q : ℝ) : State :=
  WithLp.toLp 2 (curl (κ S q 0) u.2,curl (κ S q 0) (Complex.I • u.1))

theorem raw_cont (S : ℝ) (u : H1R × H1R) : Continuous (raw S u) := by
  have c : Continuous (fun q => κ S q 0) := by unfold κ K; fun_prop
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ CField CField).symm.continuous.comp
    ((curl_cont c (continuous_const (y := u.2))).prodMk
      (curl_cont c (continuous_const (y := Complex.I • u.1))))

theorem raw_eq (hs : 0 < S) (hk : 0 < k) (u : H1R × H1R) :
    raw S u k = embed (S := S) (k := k) (potentialPair (κ_pos hs hk 0) u) := rfl

set_option maxHeartbeats 500000 in
theorem strict_interval (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (hk : 0 < k)
    {d : ℝ} (u : H1R × H1R)
    (h : d * ‖raw S u k‖^2 < ‖step P hs ht (Real.log k) (raw S u k)‖^2) :
    ∃ K : Set ℝ, IsCompact K ∧ k ∈ interior K ∧ K ⊆ Ioi 0 ∧
      ∀ q ∈ K, d * ‖raw S u q‖^2 < ‖step P hs ht (Real.log q) (raw S u q)‖^2 := by
  have a := (raw_cont S u).continuousAt (x := k)
  have m := (Real.continuousAt_log hk.ne').prodMk_nhds a
  have b := (step_cont P hs ht).continuousAt.comp (f := fun q => (Real.log q,raw S u q)) m
  have c : ∀ᶠ q in 𝓝 k, d * ‖raw S u q‖^2 < ‖step P hs ht (Real.log q) (raw S u q)‖^2 :=
    ((a.norm.pow 2).const_mul d).eventually_lt (b.norm.pow 2) h
  obtain ⟨A,hA,op,m⟩ := mem_nhds_iff.mp (c.and (Ioi_mem_nhds hk))
  obtain ⟨K,cp,hx,z⟩ := exists_compact_subset op m
  exact ⟨K,cp,hx,fun _ h => (hA (z h)).2,fun _ h => (hA (z h)).1⟩

theorem cut_packet (hs : 0 < S) (u : H1R × H1R) {K : Set ℝ} (cp : IsCompact K) :
    ∃ v : bundle S, (v.val : ℝ → State) =ᵐ[μp] K.indicator (raw S u) := by
  have i : MemLp (K.indicator (raw S u)) 2 μp := by
    obtain ⟨C,h⟩ := cp.exists_bound_of_continuousOn (raw_cont S u).continuousOn
    have m : MemLp (K.indicator (fun _ => (C:ℝ))) 2 μp :=
      memLp_indicator_const _ cp.measurableSet.nullMeasurableSet _
        (Or.inr (ne_of_lt ((Measure.restrict_apply_le _ _).trans_lt cp.measure_lt_top)))
    refine MemLp.of_le m ((raw_cont S u).aestronglyMeasurable.indicator cp.measurableSet)
      (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ K
    · rw [indicator_of_mem hq,indicator_of_mem hq,Real.norm_eq_abs]
      exact (h _ hq).trans (le_abs_self _)
    simp [hq]
  refine ⟨⟨i.toLp _,?_⟩,i.coeFn_toLp⟩
  filter_upwards [i.coeFn_toLp,ae_μp_pos] with q a hq
  rw [a]
  by_cases m : q ∈ K
  · rw [indicator_of_mem m]
    exact ⟨_,(raw_eq hs hq u).symm⟩
  rw [indicator_of_notMem m]
  exact ⟨0,rfl⟩

theorem strict_direct (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (hk : 0 < k)
    {d : ℝ} (x : Initial S k) (h : d*‖x‖^2 < ‖evolution P S k t x‖^2) :
    ∃ v : bundle S, d * ‖v‖^2 < ‖direct hp hs ht v‖^2 := by
  obtain ⟨u,rfl⟩ := (potentialPair (κ_pos hs hk 0)).surjective x
  have b : d * ‖raw S u k‖^2 < ‖step P hs ht (Real.log k) (raw S u k)‖^2 := by
    rw [raw_eq hs hk,embed_norm,step_log hp hs ht hk]; exact h
  obtain ⟨K,cp,hk',sub,m⟩ := strict_interval P hs ht hk u b
  obtain ⟨v,hv⟩ := cut_packet hs u cp
  refine ⟨v,?_⟩
  let y := direct hp hs ht v
  let g := fun a => ‖y a‖^2 - d * ‖v.val a‖^2
  have i := (Lp.memLp v.val).norm.integrable_sq.const_mul d
  have j := (Lp.memLp y).norm.integrable_sq
  have p : ∀ᵐ a ∂μp, 0 ≤ g a ∧ (a ∈ K → 0 < g a) := by
    filter_upwards [hv,output_ae hp hs ht v,ae_μp_pos] with a e f ha
    change y a = step P hs ht (Real.log a) (v.val a) at f
    unfold g
    rw [f,e]
    by_cases ha' : a ∈ K
    · rw [indicator_of_mem ha']
      exact ⟨(sub_pos.mpr (m a ha')).le,fun _ => sub_pos.mpr (m a ha')⟩
    have z : step P hs ht (Real.log a) 0 = 0 := by
      have e := step_log hp hs ht ha (0 : Initial S a)
      rw [map_zero] at e; exact e
    simp [ha',z]
  change d*‖v.val‖^2 < ‖y‖^2
  rw [spec_sq,spec_sq,← integral_const_mul,← sub_pos,← integral_sub j i]
  have l : Integrable g μp := j.sub i
  apply (integral_pos_iff_support_of_nonneg_ae (p.mono fun _ h => h.1) l).mpr
  have a : K ≤ᵐ[μp] Function.support g := p.mono fun _ h hx => (h.2 hx).ne'
  apply lt_of_lt_of_le _ (measure_mono_ae a)
  rw [μp,Measure.restrict_apply cp.measurableSet,inter_eq_self_of_subset_left sub]
  exact (isOpen_interior.measure_pos volume ⟨k,hk'⟩).trans_le (measure_mono interior_subset)

theorem gain_le_direct (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (hk : 0 < k) :
    gain P S k t ≤ ‖direct hp hs ht‖ := by
  unfold gain
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  by_contra! h
  obtain ⟨v,e⟩ := strict_direct hp hs ht hk x h
  rw [← mul_pow] at e
  exact e.not_ge (pow_le_pow_left₀ (norm_nonneg _) ((direct hp hs ht).le_opNorm v) _)

theorem direct_norm (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) :
    ‖direct hp hs ht‖ = sSup ((fun k => gain P S k t) '' Ioi 0) := by
  have b : BddAbove ((fun k => gain P S k t) '' Ioi 0) :=
    ⟨_,forall_mem_image.mpr fun k hk => gain_le_direct hp hs ht hk⟩
  have a := fun k hk => le_csSup b (mem_image_of_mem (fun k => gain P S k t)
    (mem_Ioi.mpr (show 0 < k from hk)))
  exact le_antisymm (direct_le_of_gain hp hs ht ((norm_nonneg _).trans (a 1 one_pos)) a)
    (csSup_le ⟨_,1,mem_Ioi.mpr one_pos,rfl⟩ (forall_mem_image.mpr fun k h => gain_le_direct hp hs ht h))

end Stagnation.Wave
