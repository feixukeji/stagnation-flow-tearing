import Stagnation.Assembly
import Stagnation.Window

/-! Maximizing the sharp trajectory estimates. The transition between
the short-time peak and the plateau lower estimate is in Terminal.lean. -/
open Set Filter Topology
noncomputable section
namespace Stagnation
variable {P S T a b k t : ℝ}

def packetCenter (P S k t : ℝ) := 5/28 * Real.log S + phaseIntegral P S k t

theorem band_uniform (h : GrowingBand P T) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C ≥ 0, ∃ D ≥ 1, ∃ e : ℝ → ℝ, Antitone e ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ S in atTop, ∀ k > 0, normalized S k ∈ Icc a b → ∀ t ∈ Icc 0 T,
      gain P S k t ≤ Real.exp (packetCenter P S k t + (C + e S*(W S*t))) ∧
      (D ≤ W S*t → Real.exp (packetCenter P S k t - (C + e S*(W S*t))) ≤ gain P S k t) := by
  obtain ⟨C,hC,D,hD,e,hA,he,h⟩ := h a b ha hab
  have hb := ha.trans_le hab
  have pb : 0 < b^(2/3:ℝ) := by positivity
  have pa : 0 < a^(2/3:ℝ) := by positivity
  refine ⟨C+|Real.log a|+|Real.log b|,by positivity,max 1 (D/a^(2/3:ℝ)),le_max_left _ _,
    fun S => e S*b^(2/3:ℝ), fun x y xy => mul_le_mul_of_nonneg_right (hA xy) pb.le,
    by simpa using he.mul_const (b^(2/3:ℝ)),?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with S h hs
  have hS := one_pos.trans_le hs
  have p : 0 < freqScale S := Real.rpow_pos_of_pos hS _
  have hw := W_pos hS
  have e0 : 0 ≤ e S := le_of_tendsto he ((eventually_ge_atTop S).mono fun _ h => hA h)
  intro k hk hq t ht
  have q0 := ha.trans_le hq.1
  have j : k ∈ Icc (a*S^(3/8:ℝ)) (b*freqScale S) :=
    ⟨(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs
      (show (3/8:ℝ) ≤ 3/7 by norm_num)) ha.le).trans ((le_div_iff₀ p).mp hq.1),
      (div_le_iff₀ p).mp hq.2⟩
  have up := Real.log_le_log q0 hq.2
  have low := Real.log_le_log ha hq.1
  have l : a^(2/3:ℝ)*(W S*t) ≤ k^(2/3:ℝ)*t := by
    rw [band_power hS hk,mul_assoc]; exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ha.le hq.1 (by norm_num)) (mul_nonneg hw.le ht.1)
  have u : e S*(k^(2/3:ℝ)*t) ≤ e S*b^(2/3:ℝ)*(W S*t) := by
    rw [band_power hS hk,mul_assoc (normalized _ _ ^ _),mul_assoc (e S) (b^_)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow q0.le hq.2 (by norm_num)) (mul_nonneg hw.le ht.1)) e0
  have lx := neg_le_abs (Real.log a)
  have ux := le_abs_self (Real.log b)
  obtain ⟨i,m⟩ := h k j t ht
  constructor
  · apply i.trans
    rw [Real.exp_le_exp,packetCenter,multiplier]
    linarith [abs_nonneg (Real.log a),abs_nonneg (Real.log b)]
  intro d
  have o := ((div_le_iff₀ pa).mp (le_trans (le_max_right _ _) d))
  apply le_trans _ (m (by linarith))
  rw [Real.exp_le_exp,packetCenter,multiplier]
  linarith [abs_nonneg (Real.log a),abs_nonneg (Real.log b)]

theorem terminal_of_bands (hp : 0 ≤ P) (ht : 0 < T)
    (w : GrowingBand P T) (o : OutsideBand P T) : TerminalBounds P T := by
  obtain ⟨a,ha,b,hb,J,hJ,η,hη,m⟩ := o
  obtain ⟨a',ha',b',hb',ha1,loc⟩ := B_optimizers hp ht.le
  have p : 0 < min a a' := lt_min ha ha'
  have k : min a a' ≤ max b b' := (min_le_left _ _).trans (hb.trans (le_max_left _ _))
  obtain ⟨C,hC,D,hD,e,hA,he,h⟩ := band_uniform w p k
  refine ⟨C+J+T,by positivity,D,hD,e,hA,he,?_⟩
  filter_upwards [h,m,eventually_gt_atTop 0] with S h m hs
  have hW := W_pos hs
  have pS : 0 < freqScale S := Real.rpow_pos_of_pos hs _
  intro t hT
  have t0 := hT.1
  have et : 0 ≤ e S * (W S*t) := mul_nonneg
    (le_of_tendsto he ((eventually_ge_atTop S).mono fun _ h => hA h)) (mul_nonneg hW.le t0)
  constructor
  · intro ht'
    apply M_le_of_gain hp hs t0
    intro k hk
    by_cases hq : normalized S k ∈ Icc a b
    · have q : normalized S k ∈ Icc (min a a') (max b b') :=
        ⟨(min_le_left _ _).trans hq.1, hq.2.trans (le_max_left _ _)⟩
      refine (mul_le_mul_of_nonneg_left (h k hk q t hT).1 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp,packetCenter,phaseIntegral,center]
      linarith [mul_le_mul_of_nonneg_left (I_le_B hp (norm_positive hs hk) t0) hW.le,hT.2]
    refine (mul_le_mul_of_nonneg_left (m k hk hq t hT ht') (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp,center]
    have t1 : 0 < t := pos_of_mul_pos_right (one_pos.trans_le ht') hW.le
    linarith [mul_le_of_le_one_left (mul_pos hW (B_pos hp t1)).le hη.2.le,hT.2]
  intro hdt
  have t1 : 0 < t := pos_of_mul_pos_right ((one_pos.trans_le hD).trans_le hdt) hW.le
  obtain ⟨q,hq,hell⟩ := (B_max hp t0).1
  have q0 : 0 < q := hq
  have eq : I P q t = B P t := hell
  have q' := loc t ⟨t1,hT.2⟩ q q0 eq
  have kp := mul_pos q0 pS
  have qeq : normalized S (q*freqScale S) = q := mul_div_cancel_right₀ _ pS.ne'
  have g : normalized S (q*freqScale S) ∈ Icc (min a a') (max b b') :=
    qeq.symm ▸ (show q ∈ Icc (min a a') (max b b') from
      ⟨(min_le_right _ _).trans q'.1,q'.2.trans (le_max_right _ _)⟩)
  have r := (h _ kp g t hT).2 hdt
  rw [packetCenter,phaseIntegral,qeq,eq] at r
  apply le_trans _ (M_from_gain hp hs t0 kp)
  apply le_trans _ (mul_le_mul_of_nonneg_left r (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp,center]
  linarith

theorem gap_of_outside (ht : 0 < T) (h : OutsideBand 0 T) : TailGap T := by
  obtain ⟨a,ha,b,hb,C,hC,η,hη,m⟩ := h
  have p := B_pos (P := 0) le_rfl ht
  have q := mul_lt_of_lt_one_left p hη.2
  obtain ⟨d,hd,hd'⟩ := exists_between q
  refine ⟨a,ha,b,hb,d,hd',?_⟩
  have z : Tendsto (fun S => (5/28*Real.log S+C)/W S) atTop (𝓝 0) := by
    have f := (isLittleO_log_rpow_atTop (show (0:ℝ) < 2/7 by norm_num)).tendsto_div_nhds_zero
    simpa only [W,add_div,mul_div_assoc,mul_zero,add_zero] using
      (f.const_mul (5/28:ℝ)).add ((tendsto_const_nhds (x := C)).div_atTop W_top)
  filter_upwards [m,eventually_gt_atTop 0,z.eventually (gt_mem_nhds (sub_pos.mpr hd)),
    W_top.eventually (eventually_ge_atTop (1/T))] with S h hs l r
  intro k hk nk
  have hw := W_pos hs
  by_cases pos : 0 < gain 0 S k T
  · have a := Real.log_le_log pos (h _ hk nk T ⟨ht.le,le_rfl⟩ ((div_le_iff₀ ht).mp r))
    rw [Real.log_exp] at a
    rw [div_le_iff₀ hw]
    rw [div_lt_iff₀ hw] at l
    linarith
  rw [le_antisymm (le_of_not_gt pos) (norm_nonneg _),Real.log_zero,zero_div]
  exact (mul_pos hη.1 p).le.trans hd.le

end Stagnation
