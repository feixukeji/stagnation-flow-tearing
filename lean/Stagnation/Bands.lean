import Stagnation.Quarter

/-! One estimate for all growing waves between the S^(3/8) and S^(3/7)
scales suffices for both single-trajectory conclusions. -/
open Set Filter Topology
noncomputable section
namespace Stagnation

/-- The projected growth estimate with a polynomial norm conversion
and an error small relative to the initial K₀^(2/3). -/
def WaveEstimate (P T : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ C ≥ 0, ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ S in atTop, ∀ k ∈ Icc (a*S^(3/8:ℝ)) (b*S^(3/7:ℝ)),
      |Real.log (gain P S k T) - W S * I P (k/S^(3/7:ℝ)) T| ≤
        C * Real.log S + |e S| * k^(2/3:ℝ)

variable {P T : ℝ}

theorem band_error {C r b : ℝ} {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hr : 0 < r) :
    Tendsto (fun S => C*Real.log S / S^r + |e S| *b) atTop (𝓝 0) := by
  have f := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  simpa only [abs_zero,mul_zero,zero_mul,zero_add,mul_div_assoc] using
    (f.const_mul C).add (he.abs.mul_const b)

theorem compact_of_waves (h : WaveEstimate P T) : OnCompacts P T := by
  intro a b ha hab
  obtain ⟨C,-,e,he,h⟩ := h a b ha hab
  intro ε hε
  have t := band_error (C := C) (b := b^(2/3:ℝ)) he (show (0:ℝ) < 2/7 by norm_num)
  filter_upwards [eventually_ge_atTop 1,h,t.eventually (gt_mem_nhds hε)]
    with S hs hS ht
  intro q hq
  have ps := one_pos.trans_le hs
  have pq := ha.trans_le hq.1
  have pw := W_pos ps
  have pk : 0 < S^(3/7:ℝ) := by positivity
  have k : q*S^(3/7:ℝ) ∈ Icc (a*S^(3/8:ℝ)) (b*S^(3/7:ℝ)) :=
    ⟨mul_le_mul hq.1 (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)) (by positivity) pq.le,
      mul_le_mul_of_nonneg_right hq.2 pk.le⟩
  have w := hS _ k
  have eq : (q*S^(3/7:ℝ))^(2/3:ℝ) = q^(2/3:ℝ)*W S := by
    rw [Real.mul_rpow pq.le pk.le,← Real.rpow_mul ps.le,W]; norm_num
  rw [eq,mul_div_cancel_right₀ _ pk.ne'] at w
  refine lt_of_le_of_lt ?_ ht
  rw [div_sub' pw.ne', abs_div, abs_of_pos pw]
  change _ ≤ C * Real.log S / W S + _
  have d : |e S| *q^(2/3:ℝ) ≤ |e S| *b^(2/3:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pq.le hq.2 (by norm_num)) (abs_nonneg _)
  apply le_trans (div_le_div_of_nonneg_right w pw.le)
  rw [add_div,← mul_assoc,mul_div_cancel_right₀ _ pw.ne']
  exact add_le_add le_rfl d

theorem quarter_of_waves (hP : 0 ≤ P) (ht : 0 < T) (h : WaveEstimate P T) : Quarter P T := by
  intro c hc
  obtain ⟨C,-,e,he,h⟩ := h c c hc le_rfl
  have t := band_error (C := C) (b := c^(2/3:ℝ)) he (show (0:ℝ) < 1/4 by norm_num)
  have z : Tendsto (fun S => (Real.log (gain P S (c*S^(3/8:ℝ)) T) -
      W S * I P (qBand c S) T) / S^(1/4:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t
    filter_upwards [eventually_ge_atTop 1,h] with S hs hS
    have ps := one_pos.trans_le hs
    have pw : 0 < S^(1/4:ℝ) := by positivity
    have w := hS (c*S^(3/8:ℝ)) ⟨le_rfl,mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)) hc.le⟩
    have i : c*S^(3/8:ℝ)/S^(3/7:ℝ) = qBand c S :=
      (div_eq_iff (by positivity)).mpr (qBand_k c ps).symm
    have eq : (c*S^(3/8:ℝ))^(2/3:ℝ) = c^(2/3:ℝ)*S^(1/4:ℝ) := by
      rw [Real.mul_rpow hc.le (by positivity),← Real.rpow_mul ps.le]; norm_num
    rw [eq,i] at w
    rw [Real.norm_eq_abs,abs_div,abs_of_pos pw]
    apply le_trans (div_le_div_of_nonneg_right w pw.le)
    rw [add_div,← mul_assoc,mul_div_cancel_right₀ _ pw.ne']
  simpa only [← add_div,sub_add_cancel,zero_add] using z.add (band_integral hP hc ht.le)

end Stagnation
