import Stagnation.OuterLimit
import Tearing.Space

/-! Null coordinates for the outer form. `A` is normalized on G and
differs from the localized outer mean by a functional of the trace and
the zero-mean remainder. Using this coordinate makes the trace term exact. -/
open Tearing MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation.Grow

def p := H1.ev 0
def θ := H1.expE one_pos

theorem p_apply (u : H1) : p u = H1.f u 0 := rfl
@[simp] theorem p_θ : p θ = 1 := by simp [p_apply,θ,H1.expE_f _ le_rfl]
@[simp] theorem p_G : p profile = 0 := profile_trace

def A : H1 →L[ℂ] ℂ :=
  ((Qr 0 θ : ℂ)/2) • p - (innerSL ℂ θ).comp (QOp 0)

theorem A_apply (u : H1) : A u = (Qr 0 θ : ℂ)/2 * p u - Q 0 u θ := by
  rw [← inner_QOp]; rfl

@[simp] theorem A_G : A profile = 1 := by
  rw [A_apply,p_G,Q_profile,← p_apply,p_θ]; simp

@[simp] theorem A_θ : A θ = -(Qr 0 θ : ℂ)/2 := by
  rw [A_apply,p_θ,Qs_self]; ring

def rem (u : H1) : H1 := u - p u • θ
theorem rem_mem (u : H1) : rem u ∈ H10 := by
  change p (rem u) = 0
  simp [rem]

def rest (u : H1) := Qr 0 (rem u)
theorem rest_nn (u : H1) : 0 ≤ rest u := Q0_nonneg ⟨_,rem_mem u⟩

theorem q_diagonal (k : ℝ) (u : H1) :
    Qr k u = rest u + k^2*‖H1.toL2 u‖^2 - 2*(conj (p u) * A u).re := by
  have h : Q 0 (rem u) (rem u) =
      Q 0 u u + conj (p u) * A u + conj (conj (p u) * A u) := by
    simp only [rem,A_apply,← inner_QOp,map_sub,map_smul,inner_sub_right,inner_sub_left,
      inner_smul_left,inner_smul_right]
    simp only [inner_QOp,Qs_self,map_mul,map_sub,map_div₀,Complex.conj_ofReal,
      starRingEnd_self_apply,Qs_conj,map_ofNat]
    ring
  rw [Qs_self,Qs_self] at h
  have e := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.add_re,Complex.conj_re] at e
  change _ = Qr 0 (rem u) + _ - _
  rw [e]
  unfold Qr nk2
  ring

def enOp (k : ℝ) : HH →L[ℂ] HH :=
  HH.p1.adjoint.comp ((QOp k).comp HH.p1) +
  HH.x.adjoint.comp ((LapOp k).comp HH.x)

def E (k : ℝ) (U : HH) := Qr k (HH.p1 U) + nk2 k (HH.x U)
def pair (k : ℝ) (U R : HH) := ⟪R,enOp k U⟫_ℂ

theorem pair_eq (k : ℝ) (U R : HH) :
    pair k U R = Q k (HH.p1 U) (HH.p1 R) + ipk k (HH.x U) (HH.x R) := by
  simp only [pair,enOp,add_apply,ContinuousLinearMap.comp_apply,inner_add_right,
    ContinuousLinearMap.adjoint_inner_right,inner_QOp,inner_LapOp]

theorem pair_symm (k : ℝ) (U R : HH) : conj (pair k U R) = pair k R U := by
  rw [pair_eq,pair_eq,map_add,Qs_conj,ipk_conj]

theorem pair_self (k : ℝ) (U : HH) : pair k U U = E k U := by
  rw [pair_eq,Qs_self,ipk_self,E,Complex.ofReal_add]

theorem pair_sub (k : ℝ) (U R Z : HH) (a : ℂ) :
    pair k (U-a • R) Z = pair k U Z - a * pair k R Z := by
  simp only [pair,map_sub,map_smul,inner_sub_right,inner_smul_right]

theorem E_sub (k : ℝ) (U R : HH) (a : ℂ) :
    E k (U-a • R) = E k U - 2*(conj a * pair k U R).re + ‖a‖^2 * E k R := by
  have h : pair k (U-a • R) (U-a • R) =
      pair k U U - (conj a * pair k U R + conj (conj a * pair k U R)) +
        ((‖a‖^2 : ℝ) : ℂ) * pair k R R := by
    rw [map_mul,starRingEnd_self_apply,pair_symm,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [pair,map_sub,map_smul,inner_sub_right,inner_smul_right,inner_sub_left,
      inner_smul_left]
    ring
  rw [pair_self,pair_self,pair_self] at h
  simpa only [Complex.ofReal_re,Complex.sub_re,Complex.add_re,Complex.conj_re,
    Complex.re_ofReal_mul,two_mul] using congrArg Complex.re h

def coord (d : ℝ) : HH →L[ℂ] ℂ := (p + (d:ℂ) • A).comp HH.p1
theorem coord_eq (d : ℝ) (U : HH) :
    coord d U = p (HH.p1 U) + d * A (HH.p1 U) := rfl

def N (k d : ℝ) (U : HH) := E k U + ‖coord d U‖^2 / d

theorem N_eq (k : ℝ) {d : ℝ} (hd : 0 < d) (U : HH) :
    N k d U = rest (HH.p1 U) + k^2*‖H1.toL2 (HH.p1 U)‖^2 + nk2 k (HH.x U)
      + ‖p (HH.p1 U)‖^2/d + d*‖A (HH.p1 U)‖^2 := by
  have h (x y : ℂ) : ‖x+d*y‖^2 = ‖x‖^2 + 2*d*(conj x*y).re + d^2*‖y‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [N,coord_eq,h,E,q_diagonal]
  field_simp
  ring

theorem N_nn (k : ℝ) {d : ℝ} (hd : 0 < d) (U : HH) : 0 ≤ N k d U := by
  rw [N_eq k hd]
  have := rest_nn (HH.p1 U)
  have := nk2_nonneg k (HH.x U)
  positivity

theorem E_abs (k : ℝ) {d : ℝ} (hd : 0 < d) (U : HH) : |E k U| ≤ N k d U := by
  refine abs_le.mpr ⟨?_,le_add_of_nonneg_right (by positivity)⟩
  rw [N_eq k hd,E,q_diagonal]
  have h := Complex.re_le_norm (conj (p (HH.p1 U)) * A (HH.p1 U))
  rw [norm_mul,RCLike.norm_conj] at h
  have e : 2*‖p (HH.p1 U)‖ * ‖A (HH.p1 U)‖ ≤ ‖p (HH.p1 U)‖^2/d + d*‖A (HH.p1 U)‖^2 := by
    field_simp
    linarith [sq_nonneg (‖p (HH.p1 U)‖-d*‖A (HH.p1 U)‖)]
  linarith [rest_nn (HH.p1 U),nk2_nonneg k (HH.x U),
    show 0 ≤ k^2 * ‖H1.toL2 (HH.p1 U)‖^2 by positivity]

/-- The single negative square can be cancelled exactly. -/
theorem positive {k d : ℝ} (hd : 0 < d) {R : HH} (h : E k R < 0)
    (U : HH) (hu : pair k U R = 0) :
    0 ≤ E k U ∧ (-E k R)*N k d U ≤ (‖coord d R‖^2/d - E k R) * E k U := by
  have r : 0 < ‖coord d R‖^2/d := by linarith [show 0 ≤ E k R + ‖coord d R‖^2/d from N_nn k hd R]
  have nr : coord d R ≠ 0 := by intro e; simp [e] at r
  let a := coord d U / coord d R
  have b : a * coord d R = coord d U := div_mul_cancel₀ _ nr
  have v := N_nn k hd (U-a • R)
  rw [N,E_sub,hu,map_sub,map_smul,smul_eq_mul,b] at v
  simp at v
  have e : 0 ≤ E k U := by linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖a‖) h.le]
  refine ⟨e,?_⟩
  have nv : ‖coord d U‖^2 = ‖a‖^2 * ‖coord d R‖^2 := by rw [← b,norm_mul,mul_pow]
  rw [N,nv,mul_div_assoc]
  linarith only [mul_nonneg v r.le]

end Stagnation.Grow
