import Stagnation.Early

/-! Terminal estimates imply both the fixed-time formula and the uniform
late peak. The lower estimate is only needed after a fixed delay in Wt. -/
open Filter Set Topology
noncomputable section
namespace Stagnation
variable {P S T : ℝ}

def center (P S t : ℝ) := 5/28 * Real.log S + W S * B P t

def TerminalBounds (P T : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ D ≥ 1, ∃ e : ℝ → ℝ, Antitone e ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ S in atTop, ∀ t ∈ Icc 0 T,
      (1 ≤ W S * t → M P S t ≤ Real.exp (center P S t + (C + e S * (W S*t)))) ∧
      (D ≤ W S * t → Real.exp (center P S t - (C + e S * (W S*t))) ≤ M P S t)

theorem fixed_of_terminal (hT : 0 < T) (h : TerminalBounds P T) : FixedTime P T := by
  obtain ⟨C,hC,D,hD,e,_,he,h⟩ := h
  have a : Tendsto (fun S => 5/28 * Real.log S / W S) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc,W] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 2/7 by norm_num)).tendsto_div_nhds_zero.const_mul (5/28)
  have b : Tendsto (fun S => (C + e S * (W S*T))/W S) atTop (𝓝 0) := by
    have k := ((tendsto_const_nhds (x := C)).div_atTop W_top).add (he.mul_const T)
    rw [zero_mul,add_zero] at k
    refine k.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hS
    have := W_pos hS; field_simp
  have g : Tendsto (fun S => center P S T / W S) atTop (𝓝 (B P T)) := by
    have z := a.add_const (B P T)
    rw [zero_add] at z
    refine z.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hS
    rw [center,add_div,mul_div_cancel_left₀ _ (W_pos hS).ne']
  have u := g.sub b
  have v := g.add b
  rw [sub_zero] at u
  rw [add_zero] at v
  have ev : ∀ᶠ S in atTop,
      center P S T / W S - (C + e S * (W S*T))/W S ≤ Real.log (M P S T)/W S ∧
      Real.log (M P S T)/W S ≤ center P S T / W S + (C + e S * (W S*T))/W S := by
    filter_upwards [h,eventually_gt_atTop 0,W_top.eventually (eventually_ge_atTop (D/T))]
      with S h' hS hd
    have hw := (div_le_iff₀ hT).mp hd
    obtain ⟨a,b⟩ := h' T ⟨hT.le,le_rfl⟩
    have p := (Real.exp_pos _).trans_le (b hw)
    rw [← sub_div,← add_div]
    have z := Real.log_le_log (Real.exp_pos _) (b hw)
    have y := Real.log_le_log p (a (hD.trans hw))
    rw [Real.log_exp] at z y
    exact ⟨div_le_div_of_nonneg_right z (W_pos hS).le,div_le_div_of_nonneg_right y (W_pos hS).le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' u v (ev.mono fun _ h => h.1)
    (ev.mono fun _ h => h.2)

theorem late_of_terminal (hP : 0 ≤ P) (wp : WellPosed P) (sh : ShortPeak P 1)
    (terminal : TerminalBounds P T) : LatePeak P T := by
  obtain ⟨C,hC,D,hD,e,ha,he,h⟩ := terminal
  obtain ⟨a,ap,b,bp,r⟩ := early_probe sh
  let K := max C (max (Real.log b) (D*m P - Real.log a))
  have k0 : C ≤ K := le_max_left _ _
  have k1 : Real.log b ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have k2 : D*m P - Real.log a ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hC.trans k0,e,ha,he,?_⟩
  filter_upwards [h,r,eventually_gt_atTop 0,pref_top.eventually (eventually_ge_atTop 1)]
    with S hh hr hs hp
  have e0 : 0 ≤ e S := le_of_tendsto he ((eventually_ge_atTop S).mono fun _ h => ha h)
  have hw := W_pos hs
  have ps := pref_pos hs
  obtain ⟨-,lo,hi⟩ := hr _ hp le_rfl
  rw [transition hs] at lo hi
  intro t ht ht'
  have ht0 := ht.1
  have p := peak_pos wp sh hs ht0
  have tt : (W S)⁻¹ ≤ t := by
    rw [← one_div,div_le_iff₀ hw,mul_comm]; exact ht'
  have e1 : 0 ≤ e S * (W S*t) := by positivity
  have g := peak_mono wp hs (inv_pos.mpr hw).le tt
  change |Real.log (peak P S t) - center P S t| ≤ _
  apply abs_le.mpr
  constructor
  · rcases le_total D (W S*t) with hlt|hlt
    · have lh := ((hh t ht).2 hlt).trans (M_le_peak wp hs ⟨ht0,le_rfl⟩)
      have f := Real.log_le_log (Real.exp_pos _) lh
      rw [Real.log_exp] at f; linarith
    have ll := Real.log_le_log (mul_pos ap ps) (lo.trans g)
    rw [Real.log_mul ap.ne' ps.ne',log_pref hs] at ll
    have z := (mul_le_mul_of_nonneg_left (B_le hP ht0) hw.le)
    rw [← mul_assoc] at z
    unfold center
    linarith [mul_le_mul_of_nonneg_right hlt (m_pos hP).le]
  · have hu : peak P S t ≤ Real.exp (center P S t + (K + e S*(W S*t))) := by
      refine csSup_le ⟨_,0,⟨le_rfl,ht0⟩,rfl⟩ ?_
      rintro _ ⟨u,hu,rfl⟩
      rcases le_total (W S*u) 1 with z|z
      · have ut : u ≤ (W S)⁻¹ := by
          rw [← one_div,le_div_iff₀ hw,mul_comm]; exact z
        refine ((M_le_peak wp hs ⟨hu.1,ut⟩).trans hi).trans ?_
        apply (Real.log_le_log_iff (mul_pos bp ps) (Real.exp_pos _)).mp
        rw [Real.log_mul bp.ne' ps.ne',log_pref hs,Real.log_exp,center]
        have b0 : 0 ≤ B P t := (B_zero hP).ge.trans
          ((B_strict hP).monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht0) ht0)
        linarith [mul_nonneg hw.le b0]
      refine ((hh u ⟨hu.1,hu.2.trans ht.2⟩).1 z).trans (Real.exp_le_exp.mpr ?_)
      have lt := (B_strict hP).monotoneOn (mem_Ici.mpr hu.1) (mem_Ici.mpr ht0) hu.2
      unfold center
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left lt hw.le))
        (add_le_add k0 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.2 hw.le) e0))
    have l := Real.log_le_log p hu
    rw [Real.log_exp] at l; linarith

end Stagnation
