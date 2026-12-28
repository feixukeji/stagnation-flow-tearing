import Stagnation.Grow.Coordinates
import Tearing.EnC1

/-! Derivative estimates in null coordinates, uniform down to κ = 0. -/
open Tearing Set MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation.Grow

theorem A_bound (v : H10) :
    ‖A v‖ ≤ (‖H1.d θ‖+22) * ‖H1.d v‖ := by
  have h : p v = 0 := v.2
  rw [A_apply,h,mul_zero,zero_sub,norm_neg,Q,ipk]
  simp only [Complex.ofReal_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_mul,add_zero]
  rw [add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) ?_)
  rw [mulL_add_inner bddV]
  obtain ⟨i,e⟩ := exp_w_int (show (0:ℝ) < 1/2 by norm_num)
  refine (norm_integral_le_of_norm_le (i.const_mul (11*‖H1.d v‖)) ?_).trans ?_
  case refine_2 => rw [integral_const_mul,e]; exact le_of_eq (by ring)
  filter_upwards [H1.ae_eq (v:H1),H1.ae_eq θ,ae_μp_pos] with x hv ht hx
  rw [ht,hv,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,RCLike.norm_conj,
    θ,H1.expE_f _ hx.le,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have m := H1.f_sub_zero_le (v:H1) hx.le
  rw [mem_H10.mp v.2,sub_zero] at m
  have l : √x ≤ Real.exp (x/2) := by
    nlinarith [Real.add_one_le_exp (x/2),Real.sq_sqrt hx.le,sq_nonneg (√x-1)]
  calc
    _ ≤ 11 * (Real.exp (x/2) * ‖H1.d v‖ * Real.exp (-(1*x))) := by
      gcongr
      · exact V_le hx.le
      · exact m.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
    _ = _ := by
      rw [mul_right_comm (Real.exp _),← Real.exp_add,show x/2 + -(1*x) = -(1/2*x) by ring]
      ring

def err (u : H1) := u - A u • profile

theorem err_zero_trace : ∃ C ≥ 1, ∀ u : H10, ‖H1.d (err u)‖^2 ≤ C * Qr 0 u := by
  obtain ⟨w⟩ := Mean.exists_mean
  obtain ⟨D,hD,b⟩ := derivative_coercive w
  let L := 1 + (‖H1.d θ‖+22) * ‖H1.d profile‖
  have l : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨L^2*D,one_le_mul_of_one_le_of_one_le (one_le_pow₀ l) hD,fun u => ?_⟩
  let v := (u:H1) - w.A u • profile
  have hv : v ∈ H10 := by
    unfold v; rw [mem_H10,H1.f_sub,H1.f_smul,mem_H10.mp u.2,profile_trace]; ring
  have m : w.A v = 0 := by unfold v; rw [w.map_sub,w.map_smul,w.profile_A]; ring
  have e : Qr 0 v = Qr 0 u := by
    unfold v
    rw [sub_eq_add_neg,← neg_smul]
    exact Q_trace_cancel _ (mem_H10.mp u.2) _
  have f : err u = err v := by
    simp only [v,err,map_sub,map_smul,A_G,smul_eq_mul,mul_one,sub_smul]
    abel
  have a : ‖H1.d (err v)‖ ≤ L*‖H1.d v‖ := by
    rw [err,map_sub,map_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    unfold L
    linarith [mul_le_mul_of_nonneg_right (A_bound ⟨v,hv⟩) (norm_nonneg (H1.d profile))]
  rw [f,← e,mul_assoc]
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (b ⟨v,hv⟩ m) (sq_nonneg _)

theorem err_bound : ∃ C ≥ 1, ∀ u : H1,
    ‖H1.d (err u)‖^2 ≤ C * (rest u + ‖p u‖^2) := by
  obtain ⟨B,hB,b⟩ := err_zero_trace
  let C := 2*B + 2*‖H1.d (err θ)‖^2
  refine ⟨C,by unfold C; linarith [sq_nonneg ‖H1.d (err θ)‖],fun u => ?_⟩
  have e : err u = err (rem u) + p u • err θ := by
    simp only [err,rem,map_sub,map_smul,smul_eq_mul,sub_smul,smul_sub,smul_smul]
    abel
  have z : ‖H1.d (err (rem u))‖^2 ≤ B * rest u := b ⟨_,rem_mem u⟩
  rw [e,map_add,map_smul]
  have w := norm_add_le (H1.d (err (rem u))) (p u • H1.d (err θ))
  rw [norm_smul] at w
  unfold C
  linarith only [pow_le_pow_left₀ (norm_nonneg _) w 2,z,
    sq_nonneg (‖H1.d (err (rem u))‖-‖p u‖*‖H1.d (err θ)‖),
    mul_nonneg (one_pos.trans_le hB).le (sq_nonneg ‖p u‖),
    mul_nonneg (sq_nonneg ‖H1.d (err θ)‖) (rest_nn u)]

def phys (k : ℝ) (U : HH) := nk2 k (HH.p1 U) + nk2 k (HH.x U)

theorem derivative_bound : ∃ C ≥ 1, ∀ u : H1,
    ‖H1.d u‖^2 ≤ C * (rest u + ‖p u‖^2 + ‖A u‖^2) := by
  obtain ⟨B,hB,b⟩ := err_bound
  refine ⟨2*B + 2*‖H1.d profile‖^2,by linarith [sq_nonneg ‖H1.d profile‖],fun u => ?_⟩
  have w := norm_le_norm_sub_add (H1.d u) (A u • H1.d profile)
  rw [← map_smul,← map_sub,map_smul H1.d (A u) profile,norm_smul] at w
  change ‖H1.d u‖ ≤ ‖H1.d (err u)‖ + ‖A u‖ * ‖H1.d profile‖ at w
  linarith only [pow_le_pow_left₀ (norm_nonneg _) w 2,b u,
    sq_nonneg (‖H1.d (err u)‖-‖A u‖*‖H1.d profile‖),
    mul_nonneg (one_pos.trans_le hB).le (sq_nonneg ‖A u‖),
    mul_nonneg (sq_nonneg ‖H1.d profile‖) (add_nonneg (rest_nn u) (sq_nonneg ‖p u‖))]

theorem phys_le_N : ∃ C ≥ 1, ∀ k : ℝ, ∀ d ∈ Ioc (0:ℝ) 1, ∀ U : HH,
    d * phys k U ≤ C * N k d U := by
  obtain ⟨C,hC,b⟩ := derivative_bound
  refine ⟨C,hC,fun k d hd U => ?_⟩
  have dp := hd.1
  have dc := hd.2.trans hC
  have cp := one_pos.trans_le hC
  let u := HH.p1 U
  have m : d * ‖p u‖^2 ≤ ‖p u‖^2/d := by
    rw [le_div_iff₀ dp]
    nlinarith [mul_le_mul_of_nonneg_right (show d^2 ≤ 1 by nlinarith [hd.2]) (sq_nonneg ‖p u‖)]
  have n := mul_le_of_le_one_left (rest_nn u) hd.2
  rw [N_eq k dp,phys]
  change d * (‖H1.d u‖^2 + k^2*‖H1.toL2 u‖^2 + nk2 k (HH.x U)) ≤ _
  unfold u at *
  linarith only [mul_le_mul_of_nonneg_left (b (HH.p1 U)) dp.le,
    mul_le_mul_of_nonneg_left (add_le_add n m) cp.le,
    mul_le_mul_of_nonneg_right dc (nk2_nonneg k (HH.x U)),
    mul_le_mul_of_nonneg_right dc (by positivity : 0 ≤ k^2*‖H1.toL2 (HH.p1 U)‖^2)]

end Stagnation.Grow
