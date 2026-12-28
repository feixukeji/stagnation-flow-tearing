import Stagnation.Envelope
import Stagnation.Tests

/-! Consequences of the uniform late-time error, including times tending
to zero with Wt tending to infinity. -/
open Set Filter Topology
noncomputable section
namespace Stagnation

theorem W_pos {S : ℝ} (hs : 0 < S) : 0 < W S := Real.rpow_pos_of_pos hs _
theorem pref_pos {S : ℝ} (hs : 0 < S) : 0 < prefactor S := Real.rpow_pos_of_pos hs _
theorem W_top : Tendsto W atTop atTop := tendsto_rpow_atTop (by norm_num)
theorem pref_top : Tendsto prefactor atTop atTop := tendsto_rpow_atTop (by norm_num)
theorem log_pref {S : ℝ} (hs : 0 < S) : Real.log (prefactor S) = 5/28 * Real.log S :=
  Real.log_rpow hs _

variable {P T : ℝ}

def excess (P S t : ℝ) := Real.log (peak P S t) - Real.log (prefactor S)

theorem normalized_late (late : LatePeak P T) {A t : ℝ → ℝ} {b z : ℝ}
    (ht : ∀ᶠ S in atTop, t S ∈ Icc 0 T ∧ 1 ≤ W S * t S)
    (hA : Tendsto A atTop atTop)
    (hb : Tendsto (fun S => W S * t S / A S) atTop (𝓝 b))
    (hz : Tendsto (fun S => W S * B P (t S) / A S) atTop (𝓝 z)) :
    Tendsto (fun S => excess P S (t S) / A S) atTop (𝓝 z) := by
  obtain ⟨C,hC,e,-,he,h⟩ := late
  have h0 : Tendsto (fun S => C/A S + e S * (W S*t S/A S)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop hA).add (he.mul hb)
  have h1 : Tendsto (fun S => excess P S (t S)/A S - W S*B P (t S)/A S) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [ht,h,hA.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
      with S ht' hs ha hp
    rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos ha, excess,log_pref hp,sub_sub,
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (hs _ ht'.1 ht'.2) ha.le
  simpa only [sub_add_cancel, zero_add] using h1.add hz

theorem peak_fixed (late : LatePeak P T) (hT : 0 < T) :
    Tendsto (fun S => Real.log (peak P S T) / W S) atTop (𝓝 (B P T)) := by
  have h : ∀ᶠ S in atTop, T ∈ Icc 0 T ∧ 1 ≤ W S*T := by
    filter_upwards [W_top.eventually (eventually_ge_atTop (1/T))] with S h
    exact ⟨⟨hT.le,le_rfl⟩,(div_le_iff₀ hT).mp h⟩
  have tr : ∀ x : ℝ, Tendsto (fun S => W S*x/W S) atTop (𝓝 x) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hs
    have := W_pos hs; field_simp
  have hl := normalized_late late (t := fun _ => T) h W_top (tr T) (tr (B P T))
  have hp : Tendsto (fun S => Real.log (prefactor S) / W S) atTop (𝓝 0) := by
    have f := (isLittleO_log_rpow_atTop (show (0:ℝ) < 2/7 by norm_num)).tendsto_div_nhds_zero
    have g := f.const_mul (5/28:ℝ)
    rw [mul_zero] at g
    refine g.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hs
    rw [log_pref hs,W,mul_div_assoc]
  simpa only [excess, ← add_div, sub_add_cancel, add_zero] using hl.add hp

def sample (P a L S : ℝ) := a * (L / (m P * W S))

theorem sample_pos (hP : 0 ≤ P) {a L S : ℝ} (ha : 0 < a) (hl : 0 < L) (hs : 0 < S) :
    0 < sample P a L S := mul_pos ha (div_pos hl (mul_pos (m_pos hP) (W_pos hs)))

theorem peak_sample (hP : 0 ≤ P) (late : LatePeak P 1) {a : ℝ} (ha : 0 < a)
    {L : ℝ → ℝ} (ht : Tendsto L atTop atTop)
    (hs : Tendsto (fun S => L S / W S) atTop (𝓝 0)) :
    Tendsto (fun S => excess P S (sample P a (L S) S) / L S) atTop (𝓝 a) := by
  let t := fun S => sample P a (L S) S
  have hm := m_pos hP
  have h0 : Tendsto t atTop (𝓝 0) := by
    have e := hs.const_mul (a/m P)
    rw [mul_zero] at e
    exact e.congr fun S => by unfold t sample; ring
  have h1 : Tendsto t atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h0,?_⟩
    filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with S hl h
    exact sample_pos hP ha hl h
  have eq : ∀ᶠ S in atTop, W S * t S / L S = a/m P := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with S hl h
    have := W_pos h
    unfold t sample; field_simp
  have h2 : ∀ᶠ S in atTop, t S ∈ Icc 0 1 ∧ 1 ≤ W S * t S := by
    filter_upwards [eq,h0.eventually (gt_mem_nhds one_pos), ht.eventually (eventually_ge_atTop (m P/a)),
      ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with S he h hl hl' hS
    refine ⟨⟨(sample_pos hP ha hl' hS).le,h.le⟩,?_⟩
    rw [(div_eq_iff hl'.ne').mp he]
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    rw [div_le_iff₀ ha] at hl
    linarith
  have h3 : Tendsto (fun S => W S * t S / L S) atTop (𝓝 (a/m P)) :=
    tendsto_const_nhds.congr' (eq.mono fun _ h => h.symm)
  refine normalized_late late h2 ht h3 ?_
  have f := h3.mul ((B_slope hP).comp h1)
  rw [div_mul_cancel₀ _ hm.ne'] at f
  refine f.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with S hl h
  have hp : 0 < t S := sample_pos hP ha hl h
  simp only [Function.comp_apply]; field_simp; rfl

end Stagnation
