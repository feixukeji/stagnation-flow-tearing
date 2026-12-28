import Stagnation.Rate
/-! Maximization along stretched trajectories. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Stagnation
variable {P q s t T : ℝ}

def path (P q u : ℝ) := rate P (q * Real.exp (-u))
def logRate (P x : ℝ) := rate P (Real.exp x)
def primRate (P x : ℝ) := ∫ u in (0:ℝ)..x, logRate P u

theorem path_cont (hP : 0 ≤ P) (hq : 0 < q) : Continuous (path P q) :=
  (rate_cont hP).comp_continuous (by fun_prop : Continuous (fun u => q * Real.exp (-u)))
    (fun x => mem_Ioi.mpr (by positivity))

theorem logRate_cont (hP : 0 ≤ P) : Continuous (logRate P) :=
  (rate_cont hP).comp_continuous Real.continuous_exp Real.exp_pos

theorem primRate_deriv (hP : 0 ≤ P) (x : ℝ) :
    HasDerivAt (primRate P) (logRate P x) x :=
  intervalIntegral.integral_hasDerivAt_right ((logRate_cont hP).intervalIntegrable 0 x)
    (logRate_cont hP).aestronglyMeasurable.stronglyMeasurableAtFilter
    (logRate_cont hP).continuousAt

theorem I_exp (hP : 0 ≤ P) (x t : ℝ) :
    I P (Real.exp x) t = primRate P x - primRate P (x-t) := by
  have c := logRate_cont hP
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (logRate P) x
  rw [sub_zero] at e
  rw [primRate,primRate,intervalIntegral.integral_interval_sub_left
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _), ← e]
  simp only [I,logRate,sub_eq_add_neg,Real.exp_add]

theorem I_log_deriv (hP : 0 ≤ P) (x t : ℝ) :
    HasDerivAt (fun y => I P (Real.exp y) t) (logRate P x - logRate P (x-t)) x := by
  simp_rw [I_exp hP]
  convert (primRate_deriv hP x).fun_sub
    ((primRate_deriv hP (x-t)).comp x ((hasDerivAt_id' x).sub_const t)) using 1
  all_goals simp

theorem I_cont (hP : 0 ≤ P) (t : ℝ) : ContinuousOn (fun q => I P q t) (Ioi 0) := by
  have c : Continuous (fun x => I P (Real.exp x) t) :=
    continuous_iff_continuousAt.mpr fun x => (I_log_deriv hP x t).continuousAt
  exact (c.comp_continuousOn (Real.continuousOn_log.mono
    (show Ioi (0:ℝ) ⊆ {x | x ≠ 0} from fun _ h => ne_of_gt h))).congr
    (fun _ h => by simp [Real.exp_log (mem_Ioi.mp h)])

theorem I_deriv (hP : 0 ≤ P) (hq : 0 < q) (t : ℝ) :
    HasDerivAt (I P q) (path P q t) t :=
  intervalIntegral.integral_hasDerivAt_right ((path_cont hP hq).intervalIntegrable 0 t)
    (path_cont hP hq).aestronglyMeasurable.stronglyMeasurableAtFilter
    (path_cont hP hq).continuousAt

@[simp] theorem I_zero (P q : ℝ) : I P q 0 = 0 := by simp [I]

theorem I_bounds (hP : 0 ≤ P) (hq : 0 < q) (hst : s ≤ t) {a b : ℝ}
    (ha : ∀ u ∈ Icc s t, a ≤ path P q u) (hb : ∀ u ∈ Icc s t, path P q u ≤ b) :
    (t-s)*a ≤ I P q t - I P q s ∧ I P q t - I P q s ≤ (t-s)*b := by
  have c := path_cont hP hq
  have h := intervalIntegral.integral_mono_on hst intervalIntegrable_const
    (c.intervalIntegrable s t (μ := volume)) ha
  have k := intervalIntegral.integral_mono_on hst
    (c.intervalIntegrable s t (μ := volume)) intervalIntegrable_const hb
  change (t-s)*a ≤ (∫ u in (0:ℝ)..t, path P q u) - (∫ u in (0:ℝ)..s, path P q u) ∧
    (∫ u in (0:ℝ)..t, path P q u) - (∫ u in (0:ℝ)..s, path P q u) ≤ _
  rw [intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using And.intro h k

theorem I_le (hP : 0 ≤ P) (hq : 0 < q) (hst : s ≤ t) {b : ℝ}
    (hb : ∀ u ∈ Icc s t, path P q u ≤ b) : I P q t - I P q s ≤ (t-s)*b :=
  (I_bounds hP hq hst (a := 0) (fun _ _ => (rate_pos hP (by positivity)).le) hb).2

theorem path_min (hP : 0 ≤ P) (hq : 0 < q) (hst : s ≤ t) :
    ∃ d > 0, ∀ u ∈ Icc s t, d ≤ path P q u := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst)
    (path_cont hP hq).continuousOn
  exact ⟨path P q x,rate_pos hP (mul_pos hq (Real.exp_pos _)),fun _ h => hm h⟩

theorem I_lower (hP : 0 ≤ P) (hq : 0 < q) (hst : s ≤ t) {a : ℝ}
    (ha : ∀ u ∈ Icc s t, a ≤ path P q u) : (t-s)*a ≤ I P q t - I P q s := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
    (path_cont hP hq).continuousOn
  exact (I_bounds hP hq hst ha (b := path P q x) (fun _ h => hm h)).1

theorem I_strict (hP : 0 ≤ P) (hq : 0 < q) : StrictMono (I P q) := by
  intro s t h
  obtain ⟨d,hd,he⟩ := path_min hP hq h.le
  exact sub_pos.mp ((mul_pos (sub_pos.mpr h) hd).trans_le (I_lower hP hq h.le he))

theorem positive_max {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hout : ∀ q > 0, q ∉ Icc a b → f q < f 1) :
    IsGreatest (f '' Ioi 0) (sSup (f '' Ioi 0)) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨1,ha1,hb⟩) (hf.mono fun _ h => ha.trans_le h.1)
  have h : IsGreatest (f '' Ioi 0) (f x) := by
    refine ⟨⟨x,ha.trans_le hx.1,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    by_cases h : q ∈ Icc a b
    · exact hm h
    exact (hout q hq h).le.trans (hm ⟨ha1,hb⟩)
  rw [h.csSup_eq]
  exact h

theorem uniform_tails (hP : 0 ≤ P) (hT : 0 ≤ T) {d : ℝ} (hd : 0 < d) :
    ∃ a > 0, ∃ b ≥ 1, a ≤ 1 ∧ ∀ q > 0, q ∉ Icc a b →
      ∀ u ∈ Icc 0 T, path P q u < d := by
  obtain ⟨x,hx,hx'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((rate_zero hP) (gt_mem_nhds hd))
  obtain ⟨y,hy⟩ := eventually_atTop.1 ((rate_top hP).eventually (gt_mem_nhds hd))
  refine ⟨min x 1, lt_min hx one_pos, max 1 (y * Real.exp T), le_max_left _ _,
    min_le_right _ _, fun q hq he u hu => ?_⟩
  rcases lt_or_ge q (min x 1) with h|h
  · have h1 : q * Real.exp (-u) ≤ q := mul_le_of_le_one_right hq.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1))
    exact hx' ⟨mul_pos hq (Real.exp_pos _), h1.trans_lt (h.trans_le (min_le_left _ _))⟩
  have h2 : y * Real.exp T < q := (le_max_right _ _).trans_lt (not_le.mp fun k => he ⟨h,k⟩)
  apply hy
  calc
    y = y * Real.exp T * Real.exp (-T) := by rw [mul_assoc,← Real.exp_add]; simp
    _ ≤ q * Real.exp (-T) := mul_le_mul_of_nonneg_right h2.le (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hu.2)) hq.le

theorem m_max (hP : 0 ≤ P) : IsGreatest (rate P '' Ioi 0) (m P) := by
  obtain ⟨a,ha,b,hb,ha1,h⟩ := uniform_tails hP le_rfl (rate_pos hP one_pos)
  exact positive_max (rate_cont hP) ha ha1 hb fun q hq he => by
    simpa [path] using h q hq he 0 ⟨le_rfl,le_rfl⟩

theorem I_compact (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ a > 0, ∃ b ≥ 1, a ≤ 1 ∧ ∀ t ∈ Ioc 0 T, ∀ q > 0,
      q ∉ Icc a b → I P q t < I P 1 t := by
  obtain ⟨d,hd,h⟩ := path_min hP one_pos hT
  obtain ⟨a,ha,b,hb,ha1,h'⟩ := uniform_tails hP hT (half_pos hd)
  refine ⟨a,ha,b,hb,ha1,fun t ht q hq he => ?_⟩
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have lo := I_lower hP one_pos ht.1.le fun u hu => h u (sub hu)
  have hi := I_le hP hq ht.1.le fun u hu => (h' q hq he u (sub hu)).le
  rw [I_zero] at lo hi
  nlinarith [ht.1]

theorem B_max (hP : 0 ≤ P) (ht : 0 ≤ t) :
    IsGreatest ((fun q => I P q t) '' Ioi 0) (B P t) := by
  rcases ht.eq_or_lt with h0|h0
  · subst t
    have e : IsGreatest ((fun q => I P q 0) '' Ioi 0) 0 := by
      refine ⟨⟨1,mem_Ioi.mpr one_pos,I_zero _ _⟩,?_⟩
      rintro _ ⟨x,_,rfl⟩; exact (I_zero _ _).le
    unfold B; rw [e.csSup_eq]; exact e
  obtain ⟨a,ha,b,hb,ha1,h⟩ := I_compact hP h0.le
  exact positive_max (I_cont hP t) ha ha1 hb (h t ⟨h0,le_rfl⟩)

theorem maxima (hP : 0 ≤ P) : Maxima P :=
  ⟨m_max hP, fun _ ht => B_max hP ht.le⟩
end Stagnation
