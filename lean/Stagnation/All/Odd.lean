import Stagnation.All.OddWork

/-! The two bounds for odd flux, and (small) for the full physical gain. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
noncomputable section
namespace Stagnation.All
variable {P S K T t : ℝ}

theorem time_cost (hs : 0 < S) (hk : 0 < K) (ht : t ∈ Icc 0 T) :
    (clock t*K)^2/sheet S K ≤ Real.exp (2*T)^2 * (tau S t * √(sheet S K))^2 := by
  have p := sheet_pos hs hk
  rw [div_le_iff₀ p]
  have i := pow_le_pow_left₀ (mul_nonneg (clock_nonneg ht.1) hk.le)
    (mul_le_mul_of_nonneg_right (clock_le ht) hk.le) 2
  refine i.trans_eq ?_
  rw [mul_assoc,mul_comm t K,← sheet_tau hs K t,mul_pow,mul_pow,mul_pow,Real.sq_sqrt p.le]
  ring

def oddLocal (T : ℝ) :=
  Real.exp T * (1+Real.exp (2*T)^2*(vc T*oddCap T))*Real.exp (4*clock T+1)

theorem odd_short (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K) (k : sheet S K ≤ cutoff T)
    (ht : t ∈ Icc 0 T) :
    BlockBound H10 Wave.Even P S K t
      (√(1+oddLocal T)*(1+tau S t*√(sheet S K))) := by
  intro x y d
  have a := vc_pos T
  have b := oddCap_pos T
  have h : 0 < oddLocal T := by unfold oddLocal; positivity
  have n := total_nn S K 0 x
  have u : 0 ≤ tau S t := mul_nonneg (Real.sqrt_nonneg _) ht.1
  rw [physical_zero,mul_pow,Real.sq_sqrt (by positivity)]
  rcases ht.1.eq_or_lt with rfl|p
  · rw [show clock 0 = 0 by simp [clock],d.1,physical_zero,tau]
    simp only [mul_zero,zero_mul,add_zero,one_pow,mul_one]
    exact le_mul_of_one_le_left n (by linarith)
  have z := odd_plain hp hs hk k d
    (show clock t ∈ Ioc 0 (clock T) from ⟨clock_pos p,clock_mono ht.2⟩)
  let w := tau S t * √(sheet S K)
  have wn : 0 ≤ w := by unfold w; positivity
  have l : 1+(clock t*K)^2/sheet S K*(vc T*oddCap T) ≤
      (1+Real.exp (2*T)^2*(vc T*oddCap T))*(1+w)^2 := by
    have e := mul_le_mul_of_nonneg_right (time_cost hs hk ht) (mul_pos a b).le
    change 1+_ ≤ _
    have g : 0 ≤ Real.exp (2*T)^2*(vc T*oddCap T) := by positivity
    have i := mul_nonneg g wn
    unfold w at *
    linarith only [e,g,i,wn,sq_nonneg (tau S t*√(sheet S K))]
  rw [physicalSq]
  refine (mul_le_mul (Real.exp_le_exp.mpr ht.2) z (total_nn _ _ _ _) (Real.exp_pos _).le).trans ?_
  have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right l n) (Real.exp_pos (4*clock T+1)).le) (Real.exp_pos T).le
  refine g.trans ?_
  change _ ≤ (1+oddLocal T)*(1+w)^2*total S K 0 x
  unfold oddLocal
  linarith only [mul_nonneg (sq_nonneg (1+w)) n]

theorem oddSmall (hp : 0 ≤ P) (T : ℝ) : OddSmall P T := by
  let A := √(4 * Real.exp T * Real.exp (2000*clock T))
  let D := √(1+oddLocal T)
  have a : 0 < A := by unfold A; positivity
  have d : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨A+D,by positivity,?_⟩
  intro S hs K hk t ht
  have s := one_pos.trans_le hs
  have g : 0 ≤ tau S t * √(sheet S K) := by have := ht.1; unfold tau; positivity
  rcases le_total (cutoff T) (sheet S K) with k|k
  · apply (large_block (X := H10) le_rfl (Or.inl le_rfl) hp s hk k ht).mono a.le
    exact (le_add_of_nonneg_right d).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right g))
  exact (odd_short hp s hk k ht).mono (mul_nonneg d (by linarith))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left a.le) (by linarith))

theorem small (hp : 0 ≤ P) (T : ℝ) : Small P T := small_of_odd hp (oddSmall hp T)

theorem odd_split {k u : ℝ} (p : 0 < k) (q : 0 ≤ u) :
    u*√k ≤ u^(2/3:ℝ) ∨ 1/k ≤ u^(2/3:ℝ) := by
  rcases q.eq_or_lt with rfl|q
  · left; rw [zero_mul]; positivity
  rcases le_total (k*u^(2/3:ℝ)) 1 with h|h
  · left
    have a := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul p.le,Real.sqrt_one,Real.sqrt_eq_rpow (u^_),← Real.rpow_mul q.le] at a
    have i := mul_le_mul_of_nonneg_left a (Real.rpow_pos_of_pos q (2/3:ℝ)).le
    rwa [mul_left_comm,← Real.rpow_add q,show (2/3:ℝ)+2/3*(1/2)=1 by norm_num,
      Real.rpow_one,mul_one,mul_comm] at i
  right
  rwa [div_le_iff₀ p,mul_comm]

theorem odd (hp : 0 ≤ P) (T : ℝ) : Odd P T := by
  obtain ⟨A,ha,a⟩ := oddSmall hp T
  obtain ⟨B,hb,b⟩ := odd_inverse hp T
  let C := √(4 * Real.exp T * Real.exp (2000*clock T))
  have hc : 0 < C := by unfold C; positivity
  refine ⟨A+B+C,by positivity,?_⟩
  intro S hs K hk t ht
  have s := one_pos.trans_le hs
  have u : 0 ≤ tau S t := mul_nonneg (Real.sqrt_nonneg _) ht.1
  have v := sheet_pos s hk
  have r : 0 ≤ tau S t ^ (2/3:ℝ) := by positivity
  rcases le_total (cutoff T) (sheet S K) with k|k
  · exact (large_block le_rfl (Or.inl le_rfl) hp s hk k ht).mono hc.le
      ((show C ≤ A+B+C by linarith).trans
        (le_mul_of_one_le_right (by positivity) (by linarith)))
  rcases odd_split v u with e|e
  · exact (a S hs K hk t ht).mono (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  apply (b S hs K hk k t ht).mono (by positivity)
  rw [← mul_one_div B]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

end Stagnation.All
