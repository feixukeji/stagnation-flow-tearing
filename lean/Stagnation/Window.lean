import Stagnation.Bands
import Stagnation.Cauchy

/-! Uniform single-trajectory estimates needed from the growing branch.
Here k denotes the absolute physical initial wavenumber K₀. -/
open Set Filter Topology
noncomputable section
namespace Stagnation

def freqScale (S : ℝ) := S^(3/7:ℝ)
def normalized (S k : ℝ) := k / freqScale S
def multiplier (S k : ℝ) := (5/28:ℝ)*Real.log S - (1/6:ℝ)*Real.log (normalized S k)
def phaseIntegral (P S k t : ℝ) := W S * I P (normalized S k) t

/-- Logarithm of the gain, keeping the norm conversion factor in the
upper bound at all times, and on both sides after the alignment time. -/
def GrowingBand (P T : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ C ≥ 0, ∃ D ≥ 1, ∃ e : ℝ → ℝ, Antitone e ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ S in atTop, ∀ k ∈ Icc (a*S^(3/8:ℝ)) (b*freqScale S), ∀ t ∈ Icc 0 T,
      let L := multiplier S k + phaseIntegral P S k t
      let R := C + e S * (k^(2/3:ℝ) * t)
      gain P S k t ≤ Real.exp (L+R) ∧
        (D ≤ k^(2/3:ℝ) * t → Real.exp (L-R) ≤ gain P S k t)

/-- Outside a fixed frequency interval the accumulated growth has a
strict exponential margin. -/
def OutsideBand (P T : ℝ) : Prop :=
  ∃ a > 0, ∃ b ≥ a, ∃ C ≥ 0, ∃ η ∈ Ioo (0:ℝ) 1,
    ∀ᶠ S in atTop, ∀ k > 0, normalized S k ∉ Icc a b →
      ∀ t ∈ Icc 0 T, 1 ≤ W S * t →
        gain P S k t ≤ Real.exp (5/28 * Real.log S + C + η * (W S * B P t))

variable {P T S a b k : ℝ}

theorem norm_positive (hs : 0 < S) (hk : 0 < k) : 0 < normalized S k :=
  div_pos hk (Real.rpow_pos_of_pos hs _)

theorem freq_pow (hs : 0 < S) : freqScale S ^ (2/3:ℝ) = W S := by
  rw [freqScale,← Real.rpow_mul hs.le,W]; norm_num

theorem band_power (hs : 0 < S) (hk : 0 < k) :
    k^(2/3:ℝ) = normalized S k ^ (2/3:ℝ) * W S := by
  have p : 0 < freqScale S := Real.rpow_pos_of_pos hs _
  rw [normalized,Real.div_rpow hk.le p.le,freq_pow hs,div_mul_cancel₀ _ (W_pos hs).ne']

theorem grows_lower (ha : 0 < a) (ht : 0 < T) :
    Tendsto (fun S : ℝ => (a*S^(3/8:ℝ))^(2/3:ℝ) * T) atTop atTop := by
  have t := Tendsto.const_mul_atTop (Real.rpow_pos_of_pos ha (2/3:ℝ))
    (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num))
  refine (t.atTop_mul_const ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hs
  rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_mul hs.le]; norm_num

theorem multiplier_bound (ha : 0 < a) (hab : a ≤ b) (hs : 1 ≤ S)
    (hk : k ∈ Icc (a*S^(3/8:ℝ)) (b*freqScale S)) :
    |multiplier S k| ≤ |Real.log a| + |Real.log b| + Real.log S := by
  have hp := one_pos.trans_le hs
  have hb := ha.trans_le hab
  have p := (show 0 < a*S^(3/8:ℝ) by positivity).trans_le hk.1
  have e := Real.log_le_log (show 0 < a*S^(3/8:ℝ) by positivity) hk.1
  have f := Real.log_le_log p hk.2
  rw [Real.log_mul ha.ne' (by positivity),Real.log_rpow hp] at e
  rw [freqScale,Real.log_mul hb.ne' (by positivity),Real.log_rpow hp] at f
  rw [multiplier,normalized,freqScale,Real.log_div p.ne' (by positivity),
    Real.log_rpow hp,abs_le]
  have g := Real.log_nonneg hs
  constructor <;> linarith [le_abs_self (Real.log b),neg_le_abs (Real.log b),
    le_abs_self (Real.log a),neg_le_abs (Real.log a)]

theorem wave_estimate (ht : 0 < T) (h : GrowingBand P T) : WaveEstimate P T := by
  intro a b ha hab
  obtain ⟨C,c,D,_,e,_,he,h⟩ := h a b ha hab
  let R := |Real.log a|+|Real.log b|+C
  refine ⟨1+R,by unfold R; positivity,fun S => e S*T,by simpa using he.mul_const T,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,
    (grows_lower ha ht).eventually (eventually_ge_atTop D),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with S hS hs hd ls
  intro k hk
  have h0 := one_pos.trans_le hs
  have k1 := (show 0 < a * S^(3/8:ℝ) by positivity).trans_le hk.1
  have d : D ≤ k^(2/3:ℝ)*T :=
    hd.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hk.1 (by norm_num)) ht.le)
  obtain ⟨p,q⟩ := hS k hk T ⟨ht.le,le_rfl⟩
  have m := q d
  have l := Real.log_le_log (Real.exp_pos _) m
  have u := Real.log_le_log ((Real.exp_pos _).trans_le m) p
  rw [Real.log_exp] at u l
  have z := abs_le.mp (multiplier_bound ha hab hs hk)
  have w : R ≤ R*Real.log S := le_mul_of_one_le_right (by unfold R; positivity) ls
  change |Real.log (gain P S k T) - phaseIntegral P S k T| ≤ _
  rw [abs_mul,abs_of_pos ht,abs_le]
  have r := mul_le_mul_of_nonneg_right (le_abs_self (e S))
    (show 0 ≤ k^(2/3:ℝ)*T by positivity)
  unfold R at w ⊢
  constructor <;> linarith only [l,u,z.1,z.2,r,w]

end Stagnation
