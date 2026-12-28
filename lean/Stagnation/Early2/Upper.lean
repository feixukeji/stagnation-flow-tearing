import Stagnation.All.Scales
import Stagnation.Short

/-! The upper bound for Wt ≤ 1, split at k³τ = 1. -/
open Set Filter Topology
noncomputable section
namespace Stagnation.All
variable {P T S K t : ℝ}

theorem two_early (two : Two P T) :
    ∃ C > 0, ∀ S ≥ 1, ∀ K > 0, ∀ t ∈ Icc 0 T, 1 ≤ K*t →
      sheet S K ^ 3 * tau S t ≤ 1 → t * (K*t)^2 ≤ 1 →
      gain P S K t ≤ C * (tau S t * √(sheet S K)) := by
  obtain ⟨A,ha,h⟩ := two 1 one_pos
  refine ⟨A*Real.exp (2*A), by positivity, ?_⟩
  intro S hs K hk t ht e a v
  have hs' := one_pos.trans_le hs
  have kt := one_pos.trans_le e
  have p := sheet_pos hs' hk
  have k : sheet S K ^ 2 ≤ 1 * (K*t)⁻¹ := by
    rw [one_mul,← one_div,le_div_iff₀ kt,← sheet_tau hs' K t,← mul_assoc,← pow_succ]
    exact a
  have g := h S hs K hk _ ⟨inv_pos.mpr kt,inv_le_one_of_one_le₀ e⟩ k t ht
  have i : A * t * (K * (K*t)⁻¹ + 1 / ((K*t)⁻¹)^2) ≤ 2*A := by
    rw [inv_pow,one_div,inv_inv,mul_add]
    have u : A * t * (K * (K*t)⁻¹) = A := by
      rw [show A*t*(K*(K*t)⁻¹) = A * ((K*t)*(K*t)⁻¹) by ring,mul_inv_cancel₀ kt.ne',mul_one]
    rw [u]
    linarith [mul_le_mul_of_nonneg_left v ha.le]
  refine (g.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr i) (by positivity))).trans_eq ?_
  rw [← sheet_tau hs' K t]
  have ht' : 0 < tau S t := pos_of_mul_pos_right ((sheet_tau hs' K t).symm ▸ kt) p.le
  field_simp
  rw [Real.sq_sqrt p.le]

theorem upper_low (two : Two P 1) (small : Small P 1) :
    ∃ C > 0, ∀ S ≥ 1, ∀ K > 0, ∀ t ∈ Icc 0 1, W S*t ≤ 1 →
      sheet S K ^ 3 * tau S t ≤ 1 → gain P S K t ≤ C * shortScale S t := by
  obtain ⟨A,ha,h⟩ := two_early two
  obtain ⟨D,hd,d⟩ := small 1 one_pos
  refine ⟨A+2*D,by positivity,?_⟩
  intro S hs K hk t ht hw e
  have hs' := one_pos.trans_le hs
  have u : 0 ≤ tau S t := mul_nonneg (Real.sqrt_nonneg _) ht.1
  have r : tau S t * √(sheet S K) ≤ shortScale S t := scale_low (sheet_pos hs' hk) u e
  have a : 1 ≤ shortScale S t :=
    Real.one_le_rpow (le_add_of_nonneg_right u) (by norm_num)
  have b := one_pos.trans_le a
  rcases le_total 1 (K*t) with i|i
  · refine (h S hs K hk t ht i e (visc_low hs' hk ht.1 hw e)).trans ?_
    exact mul_le_mul (by linarith) r (by positivity) (by positivity)
  refine (d S hs K hk t ht i).trans ?_
  linarith only [mul_le_mul_of_nonneg_left r hd.le,mul_le_mul_of_nonneg_left a hd.le,
    mul_pos ha b]

theorem upper_high (large : Large P 1) (high : High P 1) :
    ∃ C > 0, ∀ᶠ S in atTop, ∀ K > 0, ∀ t ∈ Icc 0 1, W S*t ≤ 1 →
      1 ≤ sheet S K ^ 3 * tau S t → gain P S K t ≤ C * shortScale S t := by
  obtain ⟨A,ha,h⟩ := high 1 one_pos
  obtain ⟨D,hd,d⟩ := large
  refine ⟨D+A*Real.exp A,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with S hS hs
  intro K hk t ht hw e
  have hs' := one_pos.trans_le hs
  have u : 0 ≤ tau S t := mul_nonneg (Real.sqrt_nonneg _) ht.1
  have a : 1 ≤ shortScale S t :=
    Real.one_le_rpow (le_add_of_nonneg_right u) (by norm_num)
  have b := one_pos.trans_le a
  rcases le_total (cutoff 1) (sheet S K) with i|i
  · exact (d S hs K hk i t ht).trans ((le_mul_of_one_le_right hd.le a).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) b.le))
  have p := norm_positive hs' hk
  have q : 1 ≤ normalized S K := by
    rw [cube_scale hs'] at e
    by_contra! l
    have l' := pow_lt_one₀ p.le l (by decide : 3 ≠ 0)
    exact (not_le.mpr l') (e.trans (mul_le_of_le_one_right (by positivity) hw))
  have z : A * (W S*t) * normalized S K ^ (-6/5:ℝ) ≤ A := by
    have z1 : normalized S K ^ (-6/5:ℝ) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos one_pos q (by norm_num)).trans (Real.one_rpow _).le
    have := mul_nonneg (W_pos hs').le ht.1
    exact (mul_le_of_le_one_right (by positivity) z1).trans (mul_le_of_le_one_right ha.le hw)
  have r : sheet S K ^ (-5/2:ℝ) ≤ shortScale S t := scale_high (sheet_pos hs' hk) u e
  refine (hS K hk q i t ht).trans ?_
  have := sheet_pos hs' hk
  calc
    _ ≤ A * shortScale S t * Real.exp A :=
      mul_le_mul (mul_le_mul_of_nonneg_left r ha.le) (Real.exp_le_exp.mpr z)
        (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by linarith [mul_pos hd b]

theorem shortUpper_of_bounds (large : Large P 1) (high : High P 1)
    (two : Two P 1) (small : Small P 1) : ShortUpper P := by
  obtain ⟨A,ha,h⟩ := upper_low two small
  obtain ⟨D,hd,d⟩ := upper_high large high
  refine ⟨max A D,lt_max_of_lt_left ha,?_⟩
  filter_upwards [d,eventually_ge_atTop 1] with S hS hs
  intro t ht hw K hk
  have u : 0 ≤ shortScale S t := by have := ht.1; unfold shortScale; positivity
  rcases le_total (sheet S K ^ 3 * tau S t) 1 with e|e
  · exact (h S hs K hk t ht hw e).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) u)
  exact (hS K hk t ht hw e).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) u)

end Stagnation.All
