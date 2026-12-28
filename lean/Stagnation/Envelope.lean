import Stagnation.Accumulation

open MeasureTheory Set Filter Topology
noncomputable section
namespace Stagnation
variable {P q s t T : ℝ}

theorem rate_le (hP : 0 ≤ P) (hq : 0 < q) : rate P q ≤ m P :=
  (m_max hP).2 ⟨q,hq,rfl⟩

theorem m_pos (hP : 0 ≤ P) : 0 < m P :=
  (rate_pos hP one_pos).trans_le (rate_le hP one_pos)

theorem I_le_B (hP : 0 ≤ P) (hq : 0 < q) (ht : 0 ≤ t) : I P q t ≤ B P t :=
  (B_max hP ht).2 ⟨q,hq,rfl⟩

theorem B_zero (hP : 0 ≤ P) : B P 0 = 0 := by
  obtain ⟨q,-,hq⟩ := (B_max hP le_rfl).1
  exact hq.symm.trans (I_zero P q)

theorem B_strict (hP : 0 ≤ P) : StrictMonoOn (B P) (Ici 0) := by
  intro x hx y hy h
  obtain ⟨q,hq,e⟩ := (B_max hP hx).1
  exact e.ge.trans_lt ((I_strict hP hq h).trans_le (I_le_B hP hq hy))

theorem B_pos (hP : 0 ≤ P) (ht : 0 < t) : 0 < B P t :=
  (B_zero hP).ge.trans_lt (B_strict hP (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht)

theorem B_lip (hP : 0 ≤ P) (hs : 0 ≤ s) (h : s ≤ t) :
    B P t - B P s ≤ (t-s)*m P := by
  obtain ⟨q,hq,e⟩ := (B_max hP (hs.trans h)).1
  exact (sub_le_sub e.ge (I_le_B hP hq hs)).trans
    (I_le hP hq h fun u _ => rate_le hP (mul_pos hq (Real.exp_pos _)))

theorem B_le (hP : 0 ≤ P) (ht : 0 ≤ t) : B P t ≤ t*m P := by
  simpa [B_zero hP] using B_lip hP le_rfl ht

theorem B_lower (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ c > 0, ∀ t ∈ Icc 0 T, t*c ≤ B P t := by
  obtain ⟨c,hc,e⟩ := path_min hP one_pos hT
  refine ⟨c,hc,fun t ht => le_trans ?_ (I_le_B hP one_pos ht.1)⟩
  simpa using I_lower hP one_pos ht.1 (a := c) (fun u hu => e u (Icc_subset_Icc_right ht.2 hu))

theorem B_cont (hP : 0 ≤ P) : ContinuousOn (B P) (Ici 0) := by
  intro t ht
  have m0 := m_pos hP
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / m P, by positivity, fun s hs hst => ?_⟩
  rw [Real.dist_eq, lt_div_iff₀ m0] at hst
  rw [Real.dist_eq]
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hst
    rw [abs_of_nonneg (sub_nonneg.mpr ((B_strict hP).monotoneOn ht hs h))]
    exact (B_lip hP ht h).trans_lt hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hst
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((B_strict hP).monotoneOn hs ht h))]
    exact (B_lip hP hs h).trans_lt hst

theorem B_slope (hP : 0 ≤ P) : Tendsto (fun t => B P t / t) (𝓝[>] 0) (𝓝 (m P)) := by
  obtain ⟨q,hq,e⟩ := (m_max hP).1
  have a : Tendsto (fun t => I P q t / t) (𝓝[>] 0) (𝓝 (m P)) := by
    have b : rate P q = m P := e
    simpa [path, b,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (I_deriv hP hq 0).tendsto_slope_zero_right
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
    (ev.mono fun _ h => div_le_div_of_nonneg_right (I_le_B hP hq h.le) h.le)
    (ev.mono fun t h => (div_le_iff₀ h).mpr (by rw [mul_comm]; exact B_le hP h.le))

theorem B_optimizers (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ a > 0, ∃ b ≥ 1, a ≤ 1 ∧ ∀ t ∈ Ioc 0 T, ∀ q > 0,
      I P q t = B P t → q ∈ Icc a b := by
  obtain ⟨a,ha,b,hb,e,h⟩ := I_compact hP hT
  exact ⟨a,ha,b,hb,e,fun t ht q hq eq => by
    by_contra hn
    exact (h t ht q hq hn).not_ge ((I_le_B hP one_pos ht.1.le).trans eq.ge)⟩

end Stagnation
