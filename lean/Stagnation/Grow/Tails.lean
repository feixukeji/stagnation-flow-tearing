import Stagnation.All.Interface
import Stagnation.Envelope

/-! §7. For the lower tail use (two) at length max(L ρ², 1/(K t)).
This choice works even if K is below the range of the frozen problem.
All constants from (two) are fixed before choosing L and the endpoints. -/
open Set Filter Topology Stagnation.All
noncomputable section
namespace Stagnation.Grow
variable {P T S K t c L C : ℝ}

def rho (S : ℝ) := S ^ (-1/14 : ℝ)

theorem rho_pos (hs : 0 < S) : 0 < rho S := Real.rpow_pos_of_pos hs _

theorem sheet_eq (hs : 0 < S) (K : ℝ) : sheet S K = normalized S K * rho S := by
  rw [sheet,normalized,freqScale,rho,Real.sqrt_eq_rpow,div_eq_mul_inv K,div_eq_mul_inv K,
    mul_assoc,← Real.rpow_neg hs.le,← Real.rpow_neg hs.le,← Real.rpow_add hs]
  norm_num

theorem rho_scale (hs : 0 < S) : freqScale S * rho S ^ 2 = W S := by
  rw [freqScale,rho,← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs,W]
  norm_num

theorem rho_four (hs : 0 < S) : W S * rho S ^ 4 = 1 := by
  rw [W,rho,← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs]
  norm_num

theorem rho_pref (hs : 0 < S) : rho S ^ (-5/2 : ℝ) = prefactor S := by
  rw [rho,← Real.rpow_mul hs.le,prefactor]; norm_num

theorem rho_tau (hs : 0 < S) (t : ℝ) :
    tau S t * √(rho S) = prefactor S * (W S * t) := by
  rw [tau,rho,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hs.le,
    mul_right_comm,← Real.rpow_add hs,prefactor,W,← mul_assoc,← Real.rpow_add hs]
  norm_num

theorem low_pref (hs : 0 < S) (hk : 0 < K) (ht : 0 ≤ t)
    (hq : normalized S K ≤ 1) :
    tau S t * √(sheet S K) ≤ prefactor S * (W S * t) := by
  rw [← rho_tau hs,sheet_eq hs]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_of_le_one_left (rho_pos hs).le hq)) (by unfold tau; positivity)

theorem choose_length (hs : 0 < S) (hk : 0 < K) (ht : 1 < K*t)
    (hL : 1 ≤ L) (hl : L*rho S^2 ≤ 1) (hq : normalized S K ≤ 1) :
    ∃ b ∈ Ioc (0:ℝ) 1, sheet S K^2 ≤ 1*b ∧
      1 / (b * √(sheet S K)) ≤ prefactor S * (W S*t) ∧
      t*(K*b + 1/b^2) ≤ 1 + (normalized S K * L + 1/L^2) * (W S*t) := by
  have h := one_pos.trans ht
  have tp := pos_of_mul_pos_right h hk.le
  have l := one_pos.trans_le hL
  have p := rho_pos hs
  have w := W_pos hs
  have sk : 0 < sheet S K := by unfold sheet; positivity
  have q := norm_positive hs hk
  let b := max (L*rho S^2) (1/(K*t))
  have b₁ : L*rho S^2 ≤ b := le_max_left _ _
  have b₂ : 1/(K*t) ≤ b := le_max_right _ _
  have bp := lt_of_lt_of_le (by positivity : 0 < L*rho S^2) b₁
  refine ⟨b,⟨bp,max_le hl ((div_le_one h).mpr ht.le)⟩,?_,?_,?_⟩
  · rw [one_mul,sheet_eq hs]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left p.le hq) 2).trans
      ((le_mul_of_one_le_left (sq_nonneg _) hL).trans b₁)
  · refine le_trans ?_ (low_pref hs hk tp.le hq)
    have e : tau S t * sheet S K = K*t := by unfold tau sheet; field_simp
    rw [div_le_iff₀ (by positivity)]
    calc
      1 ≤ b * (K*t) := (div_le_iff₀ h).mp b₂
      _ = tau S t * √(sheet S K) * (b * √(sheet S K)) := by
        rw [← e,← Real.sq_sqrt sk.le] -- square only the sheet factor
        rw [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
  have f : 1/b^2 ≤ 1/L^2 * W S := by
    rw [div_le_iff₀ (by positivity)]
    calc
      1 = 1/L^2 * W S * (L*rho S^2)^2 := by
        field_simp
        linarith [rho_four hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  have g : K * (L*rho S^2) = normalized S K * L * W S := by
    rw [← rho_scale hs,normalized]
    have : 0 < freqScale S := Real.rpow_pos_of_pos hs _
    field_simp
  have k : t * (K*b) ≤ 1 + normalized S K * L * (W S*t) := by
    rcases max_choice (L*rho S^2) (1/(K*t)) with e|e
    · rw [show b = _ from e,g]; linarith
    rw [show b = _ from e,show t*(K*(1/(K*t))) = 1 by field_simp]
    exact le_add_of_nonneg_right (by positivity)
  linarith [mul_le_mul_of_nonneg_left f tp.le]

theorem absorb_linear (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    1+x ≤ (1+4/c) * Real.exp (c/4*x) := by
  have u := Real.add_one_le_exp (c/4*x)
  have v : 1 ≤ Real.exp (c/4*x) := Real.one_le_exp (by positivity)
  have e : (4/c)*(c/4*x) = x := by field_simp
  linarith [mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans u) (by positivity : 0 ≤ 4/c)]

def tailBound (P S t C : ℝ) :=
  Real.exp (5/28 * Real.log S + C + 1/2 * (W S * B P t))

theorem tail_le (hc : 0 < c) (hs : 0 < S) (ht : 0 ≤ t) (hb : t*c ≤ B P t)
    (hC : 0 < C) {y : ℝ}
    (hy : y ≤ C * (prefactor S * (1+W S*t)) * Real.exp (c/4 * (W S*t))) :
    y ≤ tailBound P S t (Real.log (C * (1+4/c))) := by
  have hw := W_pos hs
  have hp := pref_pos hs
  have h := absorb_linear hc (mul_nonneg hw.le ht)
  refine hy.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h hp.le) hC.le) (Real.exp_pos _).le).trans ?_)
  rw [tailBound,← log_pref hs,Real.exp_add,Real.exp_add,Real.exp_log hp,
    Real.exp_log (by positivity)]
  calc
    _ = prefactor S * (C*(1+4/c)) * Real.exp (c/4*(W S*t)+c/4*(W S*t)) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hb hw.le])) (by positivity)

end Stagnation.Grow
