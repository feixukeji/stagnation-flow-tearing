import Stagnation.All.SmallEnergy

/-! Removal of the apparent singularity at k = 0 in the tearing block. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
noncomputable section
namespace Stagnation.All
variable {P S K T t L α : ℝ}

theorem clock_le (ht : t ∈ Icc 0 T) : clock t ≤ Real.exp (2*T)*t := by
  have h : 1 - Real.exp (-(2*t)) ≤ 2*t := by linarith [Real.add_one_le_exp (-(2*t))]
  have u := mul_le_mul_of_nonneg_left h (Real.exp_pos (2*t)).le
  rw [mul_sub,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne'] at u
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2))) ht.1)
  unfold clock; linarith

theorem small_initial (hs : 0 < S) (hk : 0 < K) (ht : 0 ≤ t)
    (hα : 0 ≤ α) (ha : α ≤ K*t) (x : Tear) :
    energy (localizer α) S K 0 x ≤
      6*(1+tau S t*√(sheet S K))^2*total S K 0 x := by
  have ht' : 0 ≤ tau S t := mul_nonneg (Real.sqrt_nonneg _) ht
  have h := sheet_pos hs hk
  have v : sheet S K * ‖weight (val Wave.Even x.1)‖^2 ≤ 6 * total S K 0 x :=
    (weight_initial hs hk x.1).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (en_nonneg (sq_nonneg _) _)) (by norm_num))
  have g := mul_le_mul_of_nonneg_left v (show 0 ≤ sheet S K * tau S t^2 by positivity)
  rw [← sheet_tau hs] at ha
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα ha 2)
    (sq_nonneg ‖weight (val Wave.Even x.1)‖)
  have u := total_nn S K 0 x
  have z := mul_nonneg (by positivity : 0 ≤ tau S t * √(sheet S K)) u
  rw [local_energy,add_sq,mul_pow (tau S t),Real.sq_sqrt h.le]
  linarith only [e,g,u,z]

def smallCap (T L : ℝ) := Real.exp T * Real.exp (Real.exp (2*T)*(4*T+60*β*(1+L)))

theorem small_exp (hk : 0 < K) (hl : 0 < L) (ht : t ∈ Ioc 0 T)
    (hα : α = K*t/(1+L)) :
    Real.exp t * Real.exp ((4+60*β*(K/α))*clock t) ≤ smallCap T L := by
  have p := ht.1
  have q := β_pos
  have a : 0 < α := by rw [hα]; positivity
  apply mul_le_mul (Real.exp_le_exp.mpr ht.2) _ (Real.exp_pos _).le (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left (clock_le ⟨p.le,ht.2⟩)
    (by positivity : 0 ≤ 4+60*β*(K/α))).trans ?_
  have e : K/α*t = 1+L := by rw [hα]; field_simp
  linarith only [congrArg (fun y => 60*β*Real.exp (2*T)*y) e,
    mul_le_mul_of_nonneg_left ht.2 (Real.exp_pos (2*T)).le]

theorem small_tearing (hp : 0 ≤ P) (T : ℝ) (hl : 0 < L) :
    ∃ C > 0, ∀ S > 0, ∀ K > 0, ∀ t ∈ Icc 0 T, K*t ≤ L →
      BlockBound Wave.Even H10 P S K t (C*(1+tau S t * √(sheet S K))) := by
  have b : 0 < smallCap T L := by unfold smallCap; positivity
  refine ⟨√(1+6*smallCap T L),by positivity,?_⟩
  intro S hs K hk t ht h x y d
  rcases ht.1.eq_or_lt with rfl|p
  · rw [show clock 0 = 0 by simp [clock],d.1,tau]
    simp only [mul_zero,zero_mul,add_zero,mul_one,Real.sq_sqrt (by positivity : 0 ≤ 1+6*smallCap T L)]
    exact le_mul_of_one_le_left (physical_nn _ _ _ _) (by linarith)
  let α := K*t/(1+L)
  have a : α ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold α; positivity,(div_le_one (by positivity : 0 < 1+L)).mpr (by linarith)⟩
  have ha := a.1
  have m : α ≤ K*t := div_le_self (by positivity) (by linarith)
  have u := β_pos
  have g := energy_bound (localizer α) le_top (Or.inr le_rfl) hp hs hk d
    (by positivity : 0 ≤ 4 + 60*β*(K/α)) (clock_nonneg p.le)
    (fun s _ z => local_bill hs hk a s z)
  have l := small_initial hs hk p.le ha.le m x
  have e := small_exp hk hl (show t ∈ Ioc 0 T from ⟨p,ht.2⟩) (show α = K*t/(1+L) from rfl)
  have n := total_nn S K 0 x
  let Z := (1+tau S t*√(sheet S K))^2 * total S K 0 x
  have nz : 0 ≤ Z := by unfold Z; positivity
  have z : total S K (clock t) (y (clock t)) ≤
      energy (localizer α) S K (clock t) (y (clock t)) := by
    rw [local_energy]; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [physical_zero,physicalSq,mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (z.trans (g.trans (mul_le_mul_of_nonneg_right l (Real.exp_pos _).le)))
    (Real.exp_pos _).le).trans ?_
  have f := mul_le_mul_of_nonneg_right e nz
  unfold Z at f nz
  linarith only [f,nz]

def OddSmall (P T : ℝ) : Prop :=
  ∃ C > 0, ∀ S ≥ 1, ∀ K > 0, ∀ t ∈ Icc 0 T,
    BlockBound H10 Wave.Even P S K t (C*(1+tau S t*√(sheet S K)))

theorem small_of_odd (hp : 0 ≤ P) (odd : OddSmall P T) : Small P T := by
  intro L hl
  obtain ⟨C,hc,h⟩ := small_tearing hp T hl
  obtain ⟨D,hd,d⟩ := odd
  refine ⟨max C D,lt_max_of_lt_left hc,?_⟩
  intro S hs K hk t ht g
  have a := one_pos.trans_le hs
  have e : 0 ≤ 1+tau S t*√(sheet S K) := by have := ht.1; unfold tau; positivity
  exact gain_of_blocks hp a hk ht.1 (by positivity)
    ((h S a K hk t ht g).mono (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) e))
    ((d S hs K hk t ht).mono (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) e))

end Stagnation.All
