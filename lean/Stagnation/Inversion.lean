import Stagnation.Late
/-! Inversion of the exponential part of the linear peak law. -/
open Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Stagnation

variable {P : ℝ} {ε D : ℝ → ℝ}
local notation "R" => (fun S => D S / ε S)
local notation "L" => (fun S => Real.log (R S / prefactor S))
local notation "τ" => (fun S => first P S (ε S) (D S))

theorem time_intermediate (wp : WellPosed P) (hP : 0 ≤ P) (sh : ShortPeak P 1)
    (la : LatePeak P 1) (hp : ∀ᶠ S in atTop, 0 < ε S ∧ ε S < D S)
    (hL : Tendsto L atTop atTop) (hs : Tendsto (fun S => L S / W S) atTop (𝓝 0)) :
    Equivalent τ (fun S => L S / (m P * W S)) := by
  intro η hη
  have h1 := sub_pos.mpr hη.2
  have h2 := add_pos one_pos hη.1
  have f := peak_sample hP la h1 hL hs
  have g := peak_sample hP la h2 hL hs
  filter_upwards [hp, eventually_gt_atTop 0, hL.eventually (eventually_gt_atTop 0),
    f.eventually (gt_mem_nhds (show 1-η < 1 by linarith [hη.1])),
    g.eventually (lt_mem_nhds (show 1 < 1+η by linarith [hη.1]))] with S hd hS hl a b
  have dr := hd.1.trans hd.2
  have hr := div_pos dr hd.1
  have hu := sample_pos hP h1 hl hS
  have hv := sample_pos hP h2 hl hS
  have l : excess P S (sample P (1-η) (L S) S) < L S :=
    (div_lt_one hl).mp a
  have r : L S < excess P S (sample P (1+η) (L S) S) :=
    (one_lt_div hl).mp b
  have e : L S = Real.log (R S) - Real.log (prefactor S) :=
    Real.log_div hr.ne' (pref_pos hS).ne'
  unfold excess at l r
  have u := (Real.log_lt_log_iff (peak_pos wp sh hS hu.le) hr).mp (by linarith only [l,e])
  have v := (Real.log_lt_log_iff hr (peak_pos wp sh hS hv.le)).mp (by linarith only [r,e])
  exact ⟨lower_time wp hS hd.1 u, upper_time wp hS hv hd.1 dr v⟩

theorem time_fixed (wp : WellPosed P) (hP : 0 ≤ P) (sh : ShortPeak P 1)
    (la : ∀ T > 0, LatePeak P T) (hp : ∀ᶠ S in atTop, 0 < ε S ∧ ε S < D S)
    {u : ℝ} (hu : 0 < u) (h : Tendsto (fun S => Real.log (R S) / W S) atTop (𝓝 (B P u))) :
    Tendsto τ atTop (𝓝 (ENNReal.ofReal u)) := by
  have c := ENNReal.continuous_ofReal.continuousAt (x := u)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have ev : ∀ᶠ t in 𝓝[<] u, b < ENNReal.ofReal t :=
      (c.eventually (lt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
    obtain ⟨v,hv,hv0,hvu⟩ := (ev.and (Ioo_mem_nhdsLT hu)).exists
    have z := (peak_fixed (la v hv0) hv0).eventually_lt h
      (B_strict hP (mem_Ici.mpr hv0.le) (mem_Ici.mpr hu.le) hvu)
    filter_upwards [z,hp,eventually_gt_atTop 0] with S he hd hS
    have e := (div_lt_div_iff_of_pos_right (W_pos hS)).mp he
    have r := div_pos (hd.1.trans hd.2) hd.1
    exact hv.trans_le (lower_time wp hS hd.1
      ((Real.log_lt_log_iff (peak_pos wp sh hS hv0.le) r).mp e))
  · intro b hb
    have ev : ∀ᶠ t in 𝓝[>] u, ENNReal.ofReal t < b :=
      (c.eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
    obtain ⟨v,hv,huv⟩ := (ev.and self_mem_nhdsWithin).exists
    have hv0 := hu.trans (mem_Ioi.mp huv)
    have z := h.eventually_lt (peak_fixed (la v hv0) hv0)
      (B_strict hP (mem_Ici.mpr hu.le) (mem_Ici.mpr hv0.le) huv)
    filter_upwards [z,hp,eventually_gt_atTop 0] with S he hd hS
    have e := (div_lt_div_iff_of_pos_right (W_pos hS)).mp he
    have r := div_pos (hd.1.trans hd.2) hd.1
    exact lt_of_le_of_lt (upper_time wp hS hv0 hd.1 (hd.1.trans hd.2)
      ((Real.log_lt_log_iff r (peak_pos wp sh hS hv0.le)).mp e)) hv

theorem fixed_tests (wp : WellPosed P) (sh : ShortPeak P 1)
    (hp : ∀ᶠ S in atTop, 0 < ε S ∧ ε S < D S)
    {T : ℝ} (hT : 0 < T) (la : LatePeak P T) :
    ((∃ b > B P T, ∀ᶠ S in atTop, b ≤ Real.log (R S) / W S) →
      ∀ᶠ S in atTop, Safe P S (ε S) (D S) T) ∧
    ((∃ b < B P T, ∀ᶠ S in atTop, Real.log (R S) / W S ≤ b) →
      ∀ᶠ S in atTop, Cross P S (ε S) (D S) T) := by
  constructor
  · rintro ⟨b,hb,h⟩
    filter_upwards [hp,eventually_gt_atTop 0,h,(peak_fixed la hT).eventually (gt_mem_nhds hb)]
      with S hd hS he h'
    have e := (div_lt_div_iff_of_pos_right (W_pos hS)).mp (lt_of_lt_of_le h' he)
    have d := hd.1.trans hd.2
    have v := (Real.log_lt_log_iff (peak_pos wp sh hS hT.le) (div_pos d hd.1)).mp e
    exact (safe_iff wp hS hT.le hd.1 d).mpr v.le
  · rintro ⟨b,hb,h⟩
    filter_upwards [hp,eventually_gt_atTop 0,h,(peak_fixed la hT).eventually (lt_mem_nhds hb)]
      with S hd hS he h'
    have e := (div_lt_div_iff_of_pos_right (W_pos hS)).mp (lt_of_le_of_lt he h')
    have d := hd.1.trans hd.2
    exact cross_of_lt wp hS hT hd.1 d
      ((Real.log_lt_log_iff (div_pos d hd.1) (peak_pos wp sh hS hT.le)).mp e)
end Stagnation
