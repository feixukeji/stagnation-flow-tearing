import Stagnation.Grow.Track

/-! Starting the growing cone with energy-class data. The exponentially
decaying plateau has physical energy exactly κ. -/
open Tearing Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
variable {P k d H C c l : ℝ} {R U : HH}

def seed {k : ℝ} (hk : 0 < k) := HH.mk (H1.expE hk) 0
def Entry (k : ℝ) (U : HH) : Prop := E k U ≤ 0 ∨ ∃ hk : 0 < k, U = seed hk

theorem seed_phys (hk : 0 < k) : phys k (seed hk) = k := by
  rw [phys,seed,HH.p1_mk,exp_phys]
  simp [nk2]

theorem seed_size (hk : 0 < k) (hd : 0 < d) :
    1 ≤ d*N k d (seed hk) := by
  have p : p (H1.expE hk) = 1 := by simp [p_apply,H1.expE_f _ le_rfl]
  have h : ‖Grow.p (H1.expE hk)‖^2/d ≤ N k d (seed hk) := by
    rw [N_eq k hd,seed,HH.p1_mk]
    linarith [rest_nn (H1.expE hk),nk2_nonneg k (HH.x (HH.mk (H1.expE hk) 0)),
      show 0 ≤ k^2*‖H1.toL2 (H1.expE hk)‖^2+d*‖A (H1.expE hk)‖^2 by positivity]
  rw [p,norm_one,one_pow,div_le_iff₀ hd,mul_comm] at h
  exact h

theorem seed_entry (hk : k ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1)
    (hr : Direction P k d l C c R) (hc : 0 < c) (hC : 1 ≤ C) {B : ℝ}
    (b : k*d*N k d (seed hk.1) ≤ B*phys k (seed hk.1)) :
    N k d (seed hk.1) ≤ (16*B*C^2)*amp k d R (seed hk.1) := by
  have dp := hd.1
  have cp := one_pos.trans_le hC
  have r := neg_pos.mp ((mul_pos hc dp).trans_le hr.negative)
  have z := (neg_pos.mpr r).trans_le (denominator r)
  have a : 1/2 ≤ ‖pair k (seed hk.1) (flip R)‖ := by
    rw [pair_eq,seed,flip_a,HH.p1_mk,HH.x_mk,Submodule.coe_zero,ipk_zero_left,add_zero,
      ← Qs_conj,RCLike.norm_conj]
    exact hr.seed hk.1
  have n : ‖pair k R (flip R)‖^2 ≤ 4*(C*d)^2 := by
    have y := pair_le k dp R (flip R)
    rw [flip_N] at y
    linarith only [y,pow_le_pow_left₀ (N_nn k dp R) hr.size 2]
  have g : 1/4 ≤ ‖alpha k R (seed hk.1)‖^2*(4*(C*d)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left n (sq_nonneg _))
    rw [alpha,norm_div,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ z.ne')]
    linarith only [pow_le_pow_left₀ (by norm_num) a 2]
  rw [seed_phys,mul_assoc] at b
  have u := le_of_mul_le_mul_left (b.trans_eq (mul_comm _ _)) hk.1
  have bn := (mul_nonneg dp.le (N_nn k dp (seed hk.1))).trans u
  apply le_of_mul_le_mul_left _ dp
  rw [amp]
  linarith only [u,mul_le_mul_of_nonneg_left g bn]

theorem Split.mono (b : Split k d H R) (h : H ≤ C) : Split k d C R := by
  have hp := b.pos
  have cp := hp.trans_le h
  refine ⟨b.one.trans h,b.dp,b.neg,b.size.trans (mul_le_mul_of_nonneg_right h b.dp.le),
    b.gap.trans (mul_le_mul_of_nonneg_right h (neg_pos.mpr b.neg).le),fun U => ?_⟩
  have p := amp_nn b.dp k R U
  have q := b.perp_nn U
  refine ⟨q,(b.N_perp U).trans (mul_le_mul_of_nonneg_right h q),
    (b.sum_le U).trans (mul_le_mul_of_nonneg_right h (N_nn k b.dp U)),
    (b.N_le U).trans (mul_le_mul_of_nonneg_right h (b.sum_nn U)),
    (b.cone U).trans (mul_le_mul_of_nonneg_right h (add_nonneg p (le_max_right _ _))),
    (b.E_le U).trans (sub_le_sub (mul_le_mul_of_nonneg_right h q)
      (div_le_div_of_nonneg_left p hp h))⟩

theorem uniform_split (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ H ≥ 1, ∀ {P k d l : ℝ} {R : HH}, k ∈ Ioc (0:ℝ) 1 → d ∈ Ioc (0:ℝ) 1 →
      Direction P k d l C c R → Split k d H R ∧
      ∀ U, Entry k U → N k d U ≤ H*amp k d R U := by
  obtain ⟨B,-,b⟩ := N_input
  obtain ⟨A,hA,s⟩ := make_split hC hc
  let H := max A (16*B*C^2)
  have h : A ≤ H := le_max_left _ _
  refine ⟨H,hA.trans h,?_⟩
  intro P k d l R hk hd r
  have t := (s hd.1 R r.size r.negative).mono h
  refine ⟨t,fun U e => ?_⟩
  rcases e with e|⟨p,rfl⟩
  · simpa only [max_eq_right e,add_zero] using t.cone U
  exact (seed_entry hk hd r hc hC (b _ hk _ hd _)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (amp_nn hd.1 _ _ _))

end Stagnation.Grow
