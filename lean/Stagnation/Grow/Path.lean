import Stagnation.Grow.Chain
import Stagnation.Grow.Phase

/-! Concatenation along K exp(-t). The number of steps may grow with K,
but their maximum length in layer units can be chosen arbitrarily large
after fixing the cost and the delay. -/
open Tearing Set Filter Topology Stagnation.Comoving
noncomputable section
namespace Stagnation.Grow
variable {P S K T t u b : ℝ}

def scaledB (b : ℝ) := √(mu b/J)
theorem scaledB_pos (hb : 0 < b) : 0 < scaledB b :=
  Real.sqrt_pos.mpr (div_pos (mu_pos hb) J_pos)

theorem scaled_le (hs : 0 < S) (hk : 0 < K) (hq : normalized S K ≤ b) :
    All.sheet S K / √(width K) ≤ scaledB b := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ J_pos,mul_comm,mu_scale hs hk]
  have p := norm_positive hs hk
  exact mu_strict.monotoneOn p (p.trans_le hq) hq

theorem speed_top : Tendsto speed atTop atTop :=
  (tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp
    (tendsto_id.const_mul_atTop β_pos)

theorem current_small (T : ℝ) {f : ℝ → Prop} (h : ∀ᶠ d : ℝ in 𝓝[>] 0, f d) :
    ∀ᶠ K : ℝ in atTop, ∀ t ≤ T, f (current K t) := by
  obtain ⟨δ,hδ,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have a : Tendsto width atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      (tendsto_id.const_mul_atTop β_pos)
  have q := a.mul_const (Real.exp (T/3))
  rw [zero_mul] at q
  filter_upwards [eventually_gt_atTop 0,q.eventually (gt_mem_nhds hδ)] with K hk p
  intro t ht
  refine k ⟨current_pos hk t,?_⟩
  rw [current_eq hk]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) (width_pos hk).le) p

theorem sheet_small (hb : 0 < b) :
    ∀ᶠ K : ℝ in atTop, ∀ S > 0, normalized S K ≤ b → All.sheet S K ≤ 1 := by
  have q : Continuous fun d : ℝ => scaledB b * √d := by fun_prop
  have z : ∀ᶠ d : ℝ in 𝓝[>] 0, scaledB b*√d < 1 :=
    mem_nhdsWithin_of_mem_nhds (q.continuousAt.eventually (gt_mem_nhds
      (show scaledB b*√(0:ℝ) < 1 by norm_num)))
  filter_upwards [eventually_gt_atTop 0,current_small 0 z] with K hk h
  intro S hs a
  have v := h 0 le_rfl
  rw [current_zero] at v
  exact ((div_le_iff₀ (Real.sqrt_pos.mpr (width_pos hk))).mp (scaled_le hs hk a)).trans v.le

def pathN (S K : ℝ) (x : ℝ → HH) (t : ℝ) := N (Wave.κ S K t) (current K t) (x t)
def pathE (S K : ℝ) (x : ℝ → HH) (t : ℝ) := E (Wave.κ S K t) (x t)
def pathEntry (S K : ℝ) (x : ℝ → HH) (t : ℝ) := Entry (Wave.κ S K t) (x t)
def twice (P S K t : ℝ) := 2*phaseIntegral P S K t

theorem delay_scale (hk : 0 < K) (ht : t ≤ T) {D : ℝ} (hd : 0 < D)
    (hu : 0 ≤ u) (h : D*Real.exp (2*T/3) ≤ speed K*u) :
    D*current K t^2 ≤ clock u := by
  apply le_trans _ (clock_ge u)
  apply le_of_mul_le_mul_left _ (speed_pos hk)
  rw [current_eq hk t,mul_pow,← Real.exp_nat_mul]
  have e := speed_width hk
  push_cast
  have y := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show 2*(t/3) ≤ 2*T/3 by linarith)) hd.le
  linarith only [y,h,congrArg (fun q => q*D*Real.exp (2*(t/3))) e]

theorem clock_scale (hk : 0 < K) (ht : 0 ≤ t) {L : ℝ} (hL : 0 < L)
    (hu : u ∈ Icc (0:ℝ) 1) (h : speed K*u ≤ L) :
    clock u ∈ Icc 0 (Real.exp 2*L*current K t^2) := by
  refine ⟨clock_nonneg hu.1,?_⟩
  have e : speed (Wave.K K t) * current K t ^2 = 1 := speed_width (K_pos hk _)
  have a : u ≤ L * current K t^2 := by
    have b := (mul_le_mul_of_nonneg_right (speed_decr hk ht) hu.1).trans h
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (current K t)),congrArg (· * u) e]
  have b := All.clock_le hu
  rw [mul_one] at b
  exact b.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a (Real.exp_pos _).le)

set_option maxHeartbeats 800000 in
theorem chain_uniform (hp : 0 ≤ P) (ht : 0 < T) (hb : 0 < b) :
    ∃ C ≥ 0, ∃ D ≥ 1, ∀ L > 0, ∀ ε > 0, ∀ᶠ K : ℝ in atTop, ∀ S > 0,
      normalized S K ≤ b → ∀ x, Track P S K x →
        Chain C D L ε (speed K) T (pathN S K x) (pathE S K x) (twice P S K) (pathEntry S K x) := by
  obtain ⟨C,hC,D,hD,step⟩ := local_step hp (scaledB_pos hb)
  have dp := one_pos.trans_le hD
  refine ⟨C,hC,D*Real.exp (2*T/3),one_le_mul_of_one_le_of_one_le hD
    (Real.one_le_exp (by positivity)),fun L hL ε he => ?_⟩
  have f := step (Real.exp 2*L) (by positivity) (ε/10) (by positivity)
  obtain ⟨δ,hδ,ph⟩ := phase_step hp hb (by positivity : 0 < ε/10)
  filter_upwards [eventually_gt_atTop 0,current_small T f,sheet_small hb,
    speed_top.eventually (eventually_ge_atTop (L/δ))] with K hk localLaw sm big
  intro S hs hq x y
  refine ⟨fun s _ => N_nn _ (current_pos hk s) _,fun s _ =>
    (neg_le_abs _).trans (E_abs _ (current_pos hk s) _),fun s _ h => Or.inl h,
    by simp [twice,phaseIntegral],?_⟩
  intro s h0 u hu hsu e
  have h1 : s ≤ T := by linarith
  have h2 : u ≤ δ := by
    apply le_of_mul_le_mul_left _ (speed_pos hk)
    exact e.trans ((div_le_iff₀ hδ.1).mp big)
  have uh : u ∈ Icc (0:ℝ) 1 := ⟨hu,h2.trans hδ.2⟩
  have kp := K_pos hk s
  have k : Wave.κ S K s = All.sheet S (Wave.K K s) := by
    rw [← sheet_initial,← κ_add,add_zero]
  have kl : Wave.κ S K s ≤ 1 := by
    rw [sheet_at]
    exact (mul_le_of_le_one_right (All.sheet_pos hs hk).le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr h0))).trans (sm S hs hq)
  have q := (q_decr hs hk h0).trans hq
  have z : Wave.κ S K s / √(current K s) ≤ scaledB b := by
    rw [k]; exact scaled_le hs kp q
  obtain ⟨l,hl,u1,u2⟩ := localLaw s h1 S hs _ kp (width_cube kp) _
    ⟨Wave.κ_pos hs hk s,kl⟩ k z
  have a : J*(Wave.κ S K s / √(current K s))^2 = mu (normalized S (Wave.K K s)) := by
    rw [k]; exact mu_scale hs kp
  rw [a] at u1
  have v := ph S hs K hk hq s h0 u ⟨hu,h2⟩ l hl u1
  rw [show 10*(ε/10) = ε by ring] at v
  obtain ⟨w,c,sol,r⟩ := y s h0
  have m := u2 (clock u) (clock_scale hk h0 hL uh e) (current K (s+u))
    (width_short hk uh s) _ _ c sol
  dsimp only at m
  have j : Wave.κ S K s * Comoving.r (clock u) = Wave.κ S K (s+u) := by
    rw [r_clock hu,κ_add]; unfold Wave.κ Wave.K; ring
  rw [vec_block,← r u hu,j] at m
  apply m.widen (N_nn _ (current_pos hk s) _) le_rfl
  · unfold twice; linarith only [(abs_le.mp v).1]
  · unfold twice; linarith only [(abs_le.mp v).2]
  exact fun g => ⟨delay_scale hk h1 dp hu g.1,g.2⟩

theorem trajectory (hp : 0 ≤ P) (ht : 0 < T) (hb : 0 < b) :
    ∃ C ≥ 0, ∃ D ≥ 1, ∀ ε > 0, ∀ᶠ K : ℝ in atTop, ∀ S > 0,
      normalized S K ≤ b → ∀ x, Track P S K x → ∀ t ∈ Icc 0 T,
      let f := twice P S K t
      let e := C + 2*ε*speed K*t
      pathN S K x t ≤ Real.exp (f+e) * pathN S K x 0 ∧
      (D ≤ speed K*t → pathEntry S K x 0 →
        Real.exp (f-e)*pathN S K x 0 ≤ pathN S K x t ∧
          pathN S K x t ≤ Real.exp (2*C)*(-pathE S K x t)) := by
  obtain ⟨C,hC,D,hD,g⟩ := chain_uniform hp ht hb
  have dp := one_pos.trans_le hD
  refine ⟨C,hC,2*D,by linarith,fun ε he => ?_⟩
  let L := max (2*D) (C/ε)
  have a : 0 < L := lt_max_of_lt_left (by positivity)
  have j : C ≤ ε*L := by rw [mul_comm]; exact (div_le_iff₀ he).mp (le_max_right _ _)
  filter_upwards [g L a ε he,eventually_gt_atTop 0] with K k hk
  exact fun S hs hq x w t ht =>
    (k S hs hq x w).result hC (speed_pos hk) a dp (le_max_left _ _) j ht

end Stagnation.Grow
