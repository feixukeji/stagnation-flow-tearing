import Stagnation.All.Interface

/-! Exact changes of scale. No rounding of the split frequency is needed. -/
open Set Filter Topology
noncomputable section
namespace Stagnation.All

variable {S K t : ℝ}

theorem sheet_pos (hs : 0 < S) (hk : 0 < K) : 0 < sheet S K :=
  div_pos hk (Real.sqrt_pos.mpr hs)

theorem sheet_tau (hs : 0 < S) (K t : ℝ) :
    sheet S K * tau S t = K*t := by
  unfold sheet tau
  rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hs).ne']

theorem sheet_q (hs : 0 < S) (K : ℝ) :
    sheet S K = normalized S K * S ^ (-(1/14) : ℝ) := by
  rw [sheet,normalized,freqScale,Real.sqrt_eq_rpow,div_eq_mul_inv K,div_eq_mul_inv K,
    ← Real.rpow_neg hs.le,← Real.rpow_neg hs.le,mul_assoc,← Real.rpow_add hs]
  norm_num

theorem sheet_neg_pow (hs : 0 < S) (hk : 0 < K) :
    sheet S K ^ (-5/2 : ℝ) = normalized S K ^ (-5/2 : ℝ) * prefactor S := by
  rw [sheet_q hs,Real.mul_rpow (norm_positive hs hk).le (by positivity),
    ← Real.rpow_mul hs.le,prefactor]
  norm_num

theorem tau_sqrt (hs : 0 < S) (hk : 0 < K) (t : ℝ) :
    tau S t * √(sheet S K) = prefactor S * (W S * t) * √(normalized S K) := by
  rw [sheet_q hs,Real.sqrt_mul (norm_positive hs hk).le,Real.sqrt_eq_rpow (S ^ _),
    ← Real.rpow_mul hs.le,tau,Real.sqrt_eq_rpow S,prefactor,W]
  have e : S ^ (1/2:ℝ) * S ^ ((-(1/14):ℝ)*(1/2)) = S ^ (5/28:ℝ) * S ^ (2/7:ℝ) := by
    rw [← Real.rpow_add hs,← Real.rpow_add hs]; norm_num
  linear_combination t * √(normalized S K) * e

theorem cube_scale (hs : 0 < S) (K t : ℝ) :
    sheet S K ^ 3 * tau S t = normalized S K ^ 3 * (W S * t) := by
  rw [sheet_q hs,mul_pow,tau,Real.sqrt_eq_rpow, mul_assoc,← mul_assoc _ (S ^ _ : ℝ) t,
    ← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs,W]
  norm_num

theorem visc_scale (hs : 0 < S) (hk : 0 < K) (t : ℝ) :
    t * (K*t)^2 = normalized S K ^ 2 * (W S * t)^3 := by
  have r := norm_positive hs hk
  have a := congrArg (fun z : ℝ => z^3) (band_power hs hk)
  simp only [mul_pow,← Real.rpow_mul_natCast hk.le,← Real.rpow_mul_natCast r.le] at a
  norm_num at a
  rw [mul_pow]
  linear_combination t^3 * a

theorem visc_low (hs : 0 < S) (hk : 0 < K) (ht : 0 ≤ t)
    (h : W S*t ≤ 1) (hl : sheet S K ^ 3 * tau S t ≤ 1) :
    t * (K*t)^2 ≤ 1 := by
  rw [cube_scale hs] at hl
  rw [visc_scale hs hk]
  have hw := mul_nonneg (W_pos hs).le ht
  rcases le_total (normalized S K) 1 with q|q
  · exact mul_le_one₀ (pow_le_one₀ (norm_positive hs hk).le q)
      (by positivity) (pow_le_one₀ hw h)
  refine le_trans ?_ hl
  exact mul_le_mul (pow_le_pow_right₀ q (by norm_num))
    (show (W S*t)^3 ≤ W S*t by simpa using pow_le_pow_of_le_one hw h (show 1 ≤ 3 by decide))
    (by positivity) (by have := norm_positive hs hk; positivity)

theorem scale_low {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (h : k^3*u ≤ 1) :
    u * √k ≤ (1+u) ^ (5/6 : ℝ) := by
  rcases hu.eq_or_lt with rfl|hu
  · simp
  have a := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/6)
  rw [Real.mul_rpow (by positivity) hu.le,← Real.rpow_natCast_mul hk.le,Real.one_rpow] at a
  norm_num at a
  rw [Real.sqrt_eq_rpow]
  calc
    _ = u ^ (5/6:ℝ) * (k ^ (1/2:ℝ) * u ^ (1/6:ℝ)) := by
      rw [mul_left_comm,← Real.rpow_add hu]; norm_num; ring
    _ ≤ u ^ (5/6:ℝ) := mul_le_of_le_one_right (by positivity) a
    _ ≤ _ := Real.rpow_le_rpow hu.le (by linarith) (by norm_num)

theorem scale_high {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (h : 1 ≤ k^3*u) :
    k ^ (-5/2 : ℝ) ≤ (1+u) ^ (5/6 : ℝ) := by
  have p : (k^3)⁻¹ ≤ (1+u) := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [pow_pos hk 3]
  have a := Real.rpow_le_rpow (by positivity) p (by norm_num : (0:ℝ) ≤ 5/6)
  rw [Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),
    ← Real.rpow_natCast_mul hk.le] at a
  norm_num at a
  simpa only [neg_div] using a

end Stagnation.All
