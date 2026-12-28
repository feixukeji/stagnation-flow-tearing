import Stagnation.Statement

/-! Closed-ball safety, strict comparison tests and first hitting times.
The estimates are needed only for the large-S asymptotic applications. -/
open Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Stagnation
variable {P S ε D T : ℝ}

theorem M_le_peak (wp : WellPosed P) (hS : 0 < S) {t : ℝ} (ht : t ∈ Icc 0 T) :
    M P S t ≤ peak P S T :=
  le_csSup ((wp S hS).2.1 T (ht.1.trans ht.2)) ⟨t,ht,rfl⟩

theorem peak_mono (wp : WellPosed P) (hS : 0 < S) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    peak P S s ≤ peak P S t := by
  refine csSup_le ⟨_,0,⟨le_rfl,hs⟩,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  exact M_le_peak wp hS ⟨hu.1,hu.2.trans h⟩

theorem peak_pos (wp : WellPosed P) (sh : ShortPeak P 1) (hS : 0 < S) (hT : 0 ≤ T) :
    0 < peak P S T := by
  obtain ⟨c,hc,C,hC,h⟩ := sh
  obtain ⟨R,hR,hR'⟩ := (h.and (eventually_gt_atTop 0)).exists
  have e : linear P R 0 = linear P S 0 := by
    ext u
    exact ((wp R hR').1 u).1.1.trans ((wp S hS).1 u).1.1.symm
  have h0 := (hR 0 ⟨le_rfl,one_pos.le⟩ (by simp)).1
  simp [peak,shortScale,M,e] at h0
  exact (hc.trans_le h0).trans_le (M_le_peak wp hS ⟨le_rfl,hT⟩)

theorem eval_le (wp : WellPosed P) (hS : 0 < S) {t : ℝ} (ht : t ∈ Icc 0 T)
    {u : Data} (hu : ‖u‖ ≤ ε) : ‖linear P S t u‖ ≤ peak P S T * ε := by
  refine ((linear P S t).le_opNorm u).trans ?_
  exact mul_le_mul (M_le_peak wp hS ht) hu (norm_nonneg _)
    ((norm_nonneg _).trans (M_le_peak wp hS ht))

theorem safe_iff (wp : WellPosed P) (hS : 0 < S) (hT : 0 ≤ T) (hε : 0 < ε)
    (hD : 0 < D) : Safe P S ε D T ↔ peak P S T ≤ D/ε := by
  refine ⟨fun h => ?_,fun h u hu t ht => (eval_le wp hS ht hu).trans ((le_div_iff₀ hε).mp h)⟩
  refine csSup_le ⟨_,0,⟨le_rfl,hT⟩,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hn := norm_pos_iff.mpr hu
  have a : ‖(ε / ‖u‖) • u‖ ≤ ε := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']
  have b := h _ a t ht
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity)] at b
  field_simp at b ⊢
  linarith

theorem radius (wp : WellPosed P) (sh : ShortPeak P 1) (hS : 0 < S) (hD : 0 < D)
    (hT : 0 ≤ T) : IsGreatest {ε | 0 ≤ ε ∧ Safe P S ε D T} (D/peak P S T) := by
  have p := peak_pos wp sh hS hT
  have d := div_pos hD p
  refine ⟨⟨d.le, (safe_iff wp hS hT d hD).mpr ?_⟩,?_⟩
  · field_simp; exact le_rfl
  rintro ε ⟨he,h⟩
  rcases he.eq_or_lt with rfl|he
  · exact d.le
  rw [le_div_iff₀ p,mul_comm]
  exact (le_div_iff₀ he).mp ((safe_iff wp hS hT he hD).mp h)

theorem cross_of_lt (wp : WellPosed P) (hS : 0 < S) (hT : 0 < T) (hε : 0 < ε)
    (hD : 0 < D) (h : D/ε < peak P S T) : Cross P S ε D T := by
  have hn := mt (safe_iff wp hS hT.le hε hD).mp h.not_ge
  unfold Safe at hn
  push Not at hn
  obtain ⟨u,hu,t,ht,hv⟩ := hn
  refine ⟨u,hu,?_⟩
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    have c := (((wp S hS).1 u).1.2.1.norm.continuousAt (Ici_mem_nhds hT))
    have ev : ∀ᶠ t in 𝓝[<] T, D < ‖linear P S t u‖ :=
      (c.eventually (lt_mem_nhds hv)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,hs,hs'⟩ := (ev.and (Ioo_mem_nhdsLT hT)).exists
    exact ⟨s,⟨hs'.1.le,hs'.2⟩,hs⟩
  exact ⟨t,⟨ht.1,h'⟩,hv⟩

theorem lower_time (wp : WellPosed P) (hS : 0 < S) (hε : 0 < ε)
    (h : peak P S T < D/ε) : ENNReal.ofReal T ≤ first P S ε D := by
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun u => le_iInf fun hu => le_iInf fun hd => ?_
  apply ENNReal.ofReal_le_ofReal
  exact le_of_not_gt fun h' => (lt_div_iff₀ hε).mp h |>.not_ge
    (hd.trans (eval_le wp hS ⟨ht,h'.le⟩ hu))

theorem upper_time (wp : WellPosed P) (hS : 0 < S) (hT : 0 < T) (hε : 0 < ε)
    (hD : 0 < D) (h : D/ε < peak P S T) : first P S ε D ≤ ENNReal.ofReal T := by
  obtain ⟨u,hu,t,ht,hv⟩ := cross_of_lt wp hS hT hε hD h
  exact iInf_le_of_le t (iInf_le_of_le ht.1 (iInf_le_of_le u (iInf_le_of_le hu
    (iInf_le_of_le hv.le (ENNReal.ofReal_le_ofReal ht.2.le)))))

end Stagnation
