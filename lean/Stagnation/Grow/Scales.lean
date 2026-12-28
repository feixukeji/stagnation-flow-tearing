import Stagnation.Grow.Step
import Stagnation.Grow.Tails
import Stagnation.All.Scales

open Set Filter Topology Stagnation.Comoving
noncomputable section
namespace Stagnation.Grow
variable {P S K t T u a b : ℝ}

def width (K : ℝ) := (β*K)^(-(1/3):ℝ)
def speed (K : ℝ) := (β*K)^(2/3:ℝ)
def unit := β^(2/3:ℝ)
def current (K t : ℝ) := width (Wave.K K t)

theorem unit_pos : 0 < unit := Real.rpow_pos_of_pos β_pos _
theorem width_pos (hk : 0 < K) : 0 < width K := Real.rpow_pos_of_pos (mul_pos β_pos hk) _
theorem speed_pos (hk : 0 < K) : 0 < speed K := Real.rpow_pos_of_pos (mul_pos β_pos hk) _
theorem K_pos (hk : 0 < K) (t : ℝ) : 0 < Wave.K K t := mul_pos hk (Real.exp_pos _)
theorem current_pos (hk : 0 < K) (t : ℝ) : 0 < current K t := width_pos (K_pos hk t)
theorem speed_eq (hk : 0 < K) : speed K = unit*K^(2/3:ℝ) := Real.mul_rpow β_pos.le hk.le

theorem width_cube (hk : 0 < K) : β*K = 1/(width K)^3 := by
  rw [width,← Real.rpow_mul_natCast (mul_pos β_pos hk).le]
  norm_num [Real.rpow_neg_one]

theorem speed_width (hk : 0 < K) : speed K*width K^2 = 1 := by
  have p := mul_pos β_pos hk
  rw [speed,width,← Real.rpow_mul_natCast p.le,← Real.rpow_add p]; norm_num

theorem current_eq (hk : 0 < K) (t : ℝ) :
    current K t = width K * Real.exp (t/3) := by
  rw [current,Wave.K,width,width,← mul_assoc,Real.mul_rpow (mul_pos β_pos hk).le
    (Real.exp_pos _).le,← Real.exp_mul]; ring_nf

@[simp] theorem current_zero (K : ℝ) : current K 0 = width K := by simp [current,Wave.K]

theorem speed_at (hk : 0 < K) (t : ℝ) :
    speed (Wave.K K t) = speed K * Real.exp (-2*t/3) := by
  rw [speed,speed,Wave.K,← mul_assoc,Real.mul_rpow (mul_pos β_pos hk).le
    (Real.exp_pos _).le,← Real.exp_mul]; ring_nf

theorem width_short (hk : 0 < K) (hu : u ∈ Icc (0:ℝ) 1) (t : ℝ) :
    current K (t+u) ∈ Icc (current K t) (2*current K t) := by
  have a : 1 ≤ Real.exp (u/3) := Real.one_le_exp (by linarith [hu.1])
  have b : Real.exp (u/3) ≤ 2 := by
    have z : 1/2 ≤ Real.exp (-(u/3)) := by linarith [Real.add_one_le_exp (-(u/3)),hu.2]
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)] at z
    linarith
  have h : current K (t+u) = current K t * Real.exp (u/3) := by
    rw [current_eq hk,current_eq hk,add_div,Real.exp_add,mul_assoc]
  rw [h]
  exact ⟨le_mul_of_one_le_right (current_pos hk t).le a,
    (mul_le_mul_of_nonneg_left b (current_pos hk t).le).trans_eq (mul_comm _ _)⟩

theorem norm_at (S K t : ℝ) :
    normalized S (Wave.K K t) = normalized S K * Real.exp (-t) := by
  unfold normalized Wave.K; ring

theorem mu_scale (hs : 0 < S) (hk : 0 < K) :
    J*(All.sheet S K / √(width K))^2 = mu (normalized S K) := by
  have p := norm_positive hs hk
  have w := width_pos hk
  have z : K = normalized S K * S^(3/7:ℝ) :=
    (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs (3/7:ℝ)).ne').symm
  have y : width K = (β*normalized S K)^(-(1/3):ℝ)*S^(-(1/7):ℝ) := by
    rw [width]
    nth_rw 1 [z]
    rw [← mul_assoc,Real.mul_rpow (mul_pos β_pos p).le (by positivity),
      ← Real.rpow_mul hs.le]
    norm_num
  rw [All.sheet_q hs,div_pow,Real.sq_sqrt w.le,y,mul_pow,
    ← Real.rpow_mul_natCast hs.le,show (-(1/14):ℝ)*((2:ℕ):ℝ) = -(1/7) by norm_num,
    mul_div_mul_right _ _ (Real.rpow_pos_of_pos hs _).ne',Real.rpow_neg (mul_pos β_pos p).le,
    div_inv_eq_mul,Real.mul_rpow β_pos.le p.le,mu]
  have h : normalized S K ^2 * normalized S K^(1/3:ℝ) = normalized S K^(7/3:ℝ) := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_add p]; norm_num
  rw [← h]; ring

theorem scale_rate (hs : 0 < S) (hk : 0 < K) (P t : ℝ) :
    W S*path P (normalized S K) t =
    speed (Wave.K K t) * root P (mu (normalized S (Wave.K K t))) := by
  rw [path,← norm_at,rate,speed_eq (K_pos hk t),band_power hs (K_pos hk t),
    Real.mul_rpow β_pos.le (norm_positive hs (K_pos hk t)).le,unit]
  ring

theorem multiplier_eq (hs : 0 < S) (hk : 0 < K) :
    1/(width K*√(All.sheet S K)) = β^(1/3:ℝ)*Real.exp (multiplier S K) := by
  have hb := β_pos
  have p := All.sheet_pos hs hk
  apply Real.log_injOn_pos (by have := width_pos hk; exact mem_Ioi.mpr (by positivity))
    (mem_Ioi.mpr (by positivity))
  rw [Real.log_div one_ne_zero (by have := width_pos hk; positivity),Real.log_one,
    Real.log_mul (width_pos hk).ne' (by positivity),Real.log_sqrt p.le,
    width,Real.log_rpow (mul_pos hb hk),Real.log_mul hb.ne' hk.ne',All.sheet,
    Real.log_div hk.ne' (by positivity),Real.log_sqrt hs.le,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_rpow hb,Real.log_exp,
    multiplier,normalized,freqScale,Real.log_div hk.ne' (by positivity),Real.log_rpow hs]
  ring

theorem probe_order (ha : 0 < a) :
    ∀ᶠ S : ℝ in atTop, ∀ K ≥ a*S^(3/8:ℝ), width K^2 ≤ All.sheet S K := by
  have h := β_pos
  have l := (tendsto_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).const_mul_atTop
    (show 0 < unit*a^(2/3:ℝ)*a by have := unit_pos; positivity)
  filter_upwards [eventually_gt_atTop 0,l.eventually (eventually_ge_atTop 1)] with S hs t
  intro K hk
  have q := (show 0 < a*S^(3/8:ℝ) by positivity).trans_le hk
  apply le_of_mul_le_mul_left _ (speed_pos q)
  rw [speed_width q,speed_eq q,All.sheet]
  have p : unit*a^(2/3:ℝ)*a*S^(1/8:ℝ) =
      unit*(a*S^(3/8:ℝ))^(2/3:ℝ)*(a*S^(3/8:ℝ)/√S) := by
    rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_mul hs.le,Real.sqrt_eq_rpow,
      mul_div_assoc a,← Real.rpow_sub hs]
    rw [show S^(1/8:ℝ) = S^((3/8:ℝ)*(2/3))*S^((3/8:ℝ)-1/2) by
      rw [← Real.rpow_add hs]; norm_num]
    ring
  refine t.trans (p.le.trans ?_)
  have := unit_pos
  gcongr

end Stagnation.Grow
