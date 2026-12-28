import Stagnation.Grow.Eigen
import Stagnation.Grow.Splitting

/-! Differential inequalities on one frozen time interval. They will
be applied to Steklov averages, then passed to continuous solutions. -/
open Set Filter Topology Tearing
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
variable {P k d H s r : ℝ} {R U V f : HH}

def coeff (k : ℝ) (R : HH) : HH →L[ℂ] ℂ :=
  (pair k R (flip R))⁻¹ • (innerSL ℂ (flip R)).comp (enOp k)

theorem coeff_apply (k : ℝ) (R U : HH) : coeff k R U = alpha k R U := by
  rw [alpha,div_eq_inv_mul]; rfl

def proj (k : ℝ) (R : HH) : HH →L[ℂ] HH :=
  ContinuousLinearMap.id ℂ HH - (coeff k R).smulRight R

theorem proj_apply (k : ℝ) (R U : HH) : proj k R U = complement k R U := by
  simp [proj,complement,coeff_apply]

theorem alpha_deriv (hk : 0 < k) (g : Graph P k d R ((s:ℂ) • R))
    (h : Graph P k d U (V-f)) :
    alpha k R V = (s:ℂ)*alpha k R U + alpha k R f := by
  have e := h.left_eigen hk g
  rw [pair,map_sub,inner_sub_right] at e
  simp only [alpha,pair] at *
  rw [← sub_eq_iff_eq_add,← sub_div,e,mul_div_assoc]

theorem proj_graph (hk : 0 < k) (g : Graph P k d R ((s:ℂ) • R))
    (h : Graph P k d U (V-f)) :
    Graph P k d (complement k R U) (complement k R V - complement k R f) := by
  have e := h.sub_smul g (alpha k R U)
  unfold complement
  rw [alpha_deriv hk g h,add_smul]
  convert e using 1
  rw [smul_smul,mul_comm (alpha k R U)]; abel

def ampDot (k d : ℝ) (R U V : HH) :=
  2*d*(conj (alpha k R U)*alpha k R V).re
def perpDot (k : ℝ) (R U V : HH) :=
  2*(pair k (complement k R V) (complement k R U)).re

theorem amp_error (hd : 0 < d) (hk : 0 < k) (hr : 0 < r)
    (g : Graph P k d R ((s:ℂ) • R)) (h : Graph P k d U (V-f)) :
    |ampDot k d R U V - 2*s*amp k d R U| ≤ r*amp k d R U + amp k d R f/r := by
  let a := alpha k R U
  let b := alpha k R f
  have e : ampDot k d R U V - 2*s*amp k d R U = 2*d*(conj a*b).re := by
    rw [ampDot,alpha_deriv hk g h,mul_add,mul_left_comm (conj _),
      mul_comm (conj _) (alpha k R U),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re,amp]
    unfold a b; ring
  have l := Complex.abs_re_le_norm (conj a*b)
  rw [norm_mul,RCLike.norm_conj] at l
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < 2*d)]
  refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*d)).trans ?_
  change _ ≤ r*(d*‖a‖^2)+d*‖b‖^2/r
  field_simp
  linarith [sq_nonneg (r*‖a‖-‖b‖)]

theorem perp_error (hp : 0 ≤ P) (hd : 0 < d) (hk : 0 < k) (hr : 0 < r)
    (g : Graph P k d R ((s:ℂ) • R)) (h : Graph P k d U (V-f)) :
    perpDot k R U V ≤ r*N k d (complement k R U) + (4/r)*N k d (complement k R f) := by
  have e := (proj_graph hk g h).dissipative hp hk
  have a : ∀ A B C, pair k (A-B) C = pair k A C - pair k B C :=
    fun _ _ _ => by rw [pair,map_sub,inner_sub_right]; rfl
  rw [a,Complex.sub_re] at e
  unfold perpDot
  linarith only [e,pair_young hd k (complement k R f) (complement k R U) hr,
    le_abs_self (pair k (complement k R f) (complement k R U)).re]

theorem amp_hasDeriv {y : ℝ → HH} {t : ℝ} (h : HasDerivAt y V t) (k d : ℝ) (R : HH) :
    HasDerivAt (fun u => amp k d R (y u)) (ampDot k d R (y t) V) t := by
  have a := hd_clm (hasDerivAt_const t (coeff k R)) h
  simp only [zero_apply,zero_add,coeff_apply] at a
  refine (a.norm_sq.const_mul d).congr_deriv ?_
  change d*(2*⟪alpha k R (y t),alpha k R V⟫_ℝ) = _
  rw [real_inner_eq_re_inner ℂ,ampDot,mul_comm (conj _),mul_assoc,mul_left_comm d]
  rfl

theorem map_deriv (A : HH →L[ℂ] HH) {y : ℝ → HH} {t : ℝ} (h : HasDerivAt y V t) :
    HasDerivAt (fun u => A (y u)) (A V) t :=
  (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem E_hasDeriv {y : ℝ → HH} {t : ℝ} (h : HasDerivAt y V t) (k : ℝ) :
    HasDerivAt (fun u => E k (y u)) (2*(pair k V (y t)).re) t := by
  have a := map_deriv (enOp k) h
  have b := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.inner ℂ a)
  have e (u : ℝ) : Complex.reCLM ⟪y u,enOp k (y u)⟫_ℂ = E k (y u) := by
    rw [Complex.reCLM_apply,← pair,pair_self,Complex.ofReal_re]
  simp only [Function.comp_def,e] at b
  refine b.congr_deriv ?_
  rw [Complex.reCLM_apply,Complex.add_re,← pair,← pair,← pair_symm k V (y t),Complex.conj_re]
  ring

theorem perp_hasDeriv {y : ℝ → HH} {t : ℝ} (h : HasDerivAt y V t) (k : ℝ) (R : HH) :
    HasDerivAt (fun u => perp k R (y u)) (perpDot k R (y t) V) t := by
  have a := map_deriv (proj k R) h
  simp only [proj_apply] at a
  exact E_hasDeriv a k

def loss (k d r : ℝ) (R U f : HH) :=
  r*amp k d R U + amp k d R f/r +
  (r*N k d (complement k R U) + (4/r)*N k d (complement k R f))

namespace Split

theorem pos (b : Split k d H R) : 0 < H := one_pos.trans_le b.one
theorem perp_nn (b : Split k d H R) (U : HH) : 0 ≤ perp k R U := (b.bounds U).1
theorem sum_nn (b : Split k d H R) (U : HH) : 0 ≤ sum k d R U :=
  add_nonneg (amp_nn b.dp _ _ _) (b.perp_nn U)
theorem N_perp (b : Split k d H R) (U : HH) :
    N k d (complement k R U) ≤ H*perp k R U := (b.bounds U).2.1
theorem sum_le (b : Split k d H R) (U : HH) : sum k d R U ≤ H*N k d U := (b.bounds U).2.2.1
theorem N_le (b : Split k d H R) (U : HH) : N k d U ≤ H*sum k d R U := (b.bounds U).2.2.2.1
theorem cone (b : Split k d H R) (U : HH) :
    N k d U ≤ H*(amp k d R U + max (E k U) 0) := (b.bounds U).2.2.2.2.1
theorem E_le (b : Split k d H R) (U : HH) :
    E k U ≤ H*perp k R U - amp k d R U/H := (b.bounds U).2.2.2.2.2

theorem loss_nn (b : Split k d H R) (hr : 0 < r) (U f : HH) :
    0 ≤ loss k d r R U f := by
  unfold loss
  exact add_nonneg (add_nonneg (mul_nonneg hr.le (amp_nn b.dp _ _ _))
    (div_nonneg (amp_nn b.dp _ _ _) hr.le))
    (add_nonneg (mul_nonneg hr.le (N_nn _ b.dp _)) (mul_nonneg (by positivity) (N_nn _ b.dp _)))

theorem loss_le (b : Split k d H R) (hr : 0 < r) (h : N k d f ≤ r^2*N k d U) :
    loss k d r R U f ≤ (H+4*H^3)*r*sum k d R U := by
  have p := b.pos
  have a : r*amp k d R U + r*N k d (complement k R U) ≤ H*r*sum k d R U := by
    unfold sum
    linarith only [mul_le_mul_of_nonneg_left (b.N_perp U) hr.le,
      mul_le_mul_of_nonneg_right b.one (mul_nonneg hr.le (amp_nn b.dp k R U))]
  have z : amp k d R f/r + (4/r)*N k d (complement k R f) ≤ (4/r)*H*sum k d R f := by
    unfold sum
    field_simp
    linarith only [b.N_perp f,mul_le_mul_of_nonneg_right b.one (amp_nn b.dp k R f),
      amp_nn b.dp k R f]
  have t := (b.sum_le f).trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (b.N_le U) (sq_nonneg _))) p.le)
  have l := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 4/r*H)
  rw [show 4/r*H*(H*(r^2*(H*sum k d R U))) = 4*H^3*r*sum k d R U by field_simp] at l
  unfold loss
  linarith only [a,z,l]

end Split
end Stagnation.Grow
