import Stagnation.All.OddSize

/-! Lipschitz bounds for the first-order magnetic coupling in material
variables. A factor (1+x)⁻¹ in the slope estimate keeps the bounds
independent of the low-frequency gap. -/
open Tearing Set Filter Topology MeasureTheory
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Grow
variable {t x : ℝ}

theorem time_nn (t : ℝ) : 0 ≤ time t :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (le_max_right _ _)))) (by norm_num)

theorem time_le (h : 0 ≤ t) : time t ≤ t := by
  rw [time,max_eq_left h]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+2*t)]

theorem rpow_change (h : 0 ≤ t) (n : ℕ) : |r t^n-1| ≤ n*t := by
  rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ (r_pos t).le (r_le _))),
    r,← Real.exp_nat_mul]
  linarith [Real.add_one_le_exp ((n:ℝ)*(-time t)),
    mul_le_mul_of_nonneg_left (time_le h) (Nat.cast_nonneg n)]

theorem r0 : r 0 = 1 := by simp [r,time]

theorem small_r (h : t ∈ Icc (0:ℝ) (1/8)) : 1/2 ≤ r t^4 := by
  have e := (abs_le.mp (rpow_change h.1 4)).1
  norm_num at e
  linarith [h.2]

theorem field_diff (ht : 0 ≤ t) (hx : 0 < x) :
    |G (r t*x)-G x| ≤ 40*t := by
  have a := scaled_diff (g := deriv G) (fun x => by rw [dG_eq]; exact G_deriv x)
    (C := 40) (fun x hx => by linarith [dG_weight hx.le,G_le_four hx,le_abs_self (G x)])
    hx (time t) 0
  simp only [scaled,neg_zero,Real.exp_zero,one_mul,sub_zero,abs_of_nonneg (time_nn t)] at a
  exact a.trans (mul_le_mul_of_nonneg_left (time_le ht) (by norm_num))

theorem slope_diff_small (ht : 0 ≤ t) (hx : 0 < x) :
    |r t * deriv G (r t*x)-deriv G x| ≤ 32*t := by
  have a := scaled_diff (g := deriv (deriv G)) (fun x => by rw [ddG_eq]; exact G_second x)
    (C := 22) (fun x hx => by linarith [mul_le_mul_of_nonneg_left (ddG_le hx) hx.le,G_tail hx])
    hx (time t) 0
  simp only [scaled,neg_zero,Real.exp_zero,one_mul,sub_zero,abs_of_nonneg (time_nn t)] at a
  have b := rpow_change ht 1
  simp only [pow_one,Nat.cast_one,one_mul] at b
  have m : |deriv G x| ≤ 10 := by
    linarith [dG_bound hx.le,abs_nonneg (deriv G x),mul_nonneg (sq_nonneg x) (abs_nonneg (deriv G x))]
  rw [show r t * deriv G (r t*x)-deriv G x =
    r t*(deriv G (r t*x)-deriv G x)+(r t-1)*deriv G x by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (r_pos t)]
  have y := mul_le_mul b m (abs_nonneg _) ht
  change |deriv G (r t*x)-deriv G x| ≤ _ at a
  linarith only [y,time_le ht,(mul_le_of_le_one_left (abs_nonneg _) (r_le t)).trans a]

theorem slope_diff_far (ht : 0 ≤ t) (hx : 0 < x) :
    x * |r t * deriv G (r t*x)-deriv G x| ≤ 52000*t := by
  let w := fun x => x*deriv G x
  let v := fun x => deriv G x + x*deriv (deriv G) x
  have d (x : ℝ) : HasDerivAt w (v x) x := by
    have h := (G_second x).differentiableAt.hasDerivAt
    exact ((hasDerivAt_id' x).fun_mul h).congr_deriv (by unfold v; ring)
  have b (x : ℝ) (hx : 0 < x) : x*|v x| ≤ 52000 := by
    unfold v
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx.le).trans ?_
    rw [V_mul x hx,abs_mul,abs_neg,abs_mul,abs_of_pos hx]
    linarith only [dG_weight hx.le,G_le_four hx,le_abs_self (G x),
      mul_le_mul_of_nonneg_right (All.V_decay hx) (abs_nonneg (G x))]
  have a := scaled_diff d b hx (time t) 0
  simp only [scaled,neg_zero,Real.exp_zero,one_mul,sub_zero,abs_of_nonneg (time_nn t),w] at a
  nth_rw 1 [← abs_of_pos hx]
  rw [← abs_mul,mul_sub,← mul_assoc,mul_comm x (r t)]
  exact a.trans (mul_le_mul_of_nonneg_left (time_le ht) (by norm_num))

theorem slope_diff (ht : 0 ≤ t) (hx : 0 < x) :
    |r t * deriv G (r t*x)-deriv G x| ≤ 52032*t*All.w x := by
  rw [All.w,abs_of_pos hx,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [slope_diff_small ht hx,slope_diff_far ht hx]

theorem field_change (ht : 0 ≤ t) (u : L2) :
    ‖field t u-field 0 u‖ ≤ 40*β*t*‖u‖ := by
  have bp := β_pos
  apply L2.norm_le_of_ae (by positivity)
  filter_upwards [Lp.coeFn_sub (field t u) (field 0 u),field_value t u,field_value 0 u,
    ae_μp_pos] with x a b c hx
  rw [a,Pi.sub_apply,b,c,r0,one_mul,F,F,← sub_mul,← Complex.ofReal_sub,← mul_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos bp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (field_diff ht hx) bp.le]

theorem slope_change (ht : 0 ≤ t) (u : L2) :
    ‖Comoving.slope t u-Comoving.slope 0 u‖ ≤ 52032*β*t*‖All.weight u‖ := by
  have bp := β_pos
  apply L2.norm_le_of_ae (by positivity)
  rw [← Comoving.B_slope,← Comoving.B_slope,All.weight]
  filter_upwards [Lp.coeFn_sub (mulL (Bx t) u) (mulL (Bx 0) u),
    mulL_ae (B_C1 t).bm' u,mulL_ae (B_C1 0).bm' u,mulL_ae All.wC1.bm u,ae_μp_pos]
    with x a b c e hx
  rw [a,Pi.sub_apply,b,c,e,Bx_eq,Bx_eq,r0,one_mul,mul_one,← sub_mul,← Complex.ofReal_sub,
    mul_assoc,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos bp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (All.w_pos x),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (slope_diff ht hx) bp.le]

theorem field_bound (s : ℝ) (u : L2) : ‖field s u‖ ≤ 4*β*‖u‖ := by
  have bp := β_pos
  apply L2.norm_le_of_ae (by positivity)
  filter_upwards [field_value s u,ae_μp_pos] with x h hx
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,F,abs_mul,abs_of_pos bp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (G_le_four (mul_pos (r_pos s) hx)) bp.le]

end Stagnation.Grow
