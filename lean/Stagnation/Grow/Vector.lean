import Stagnation.Grow.Frozen

/-! Eigenvectors in energy variables and the duality relation. -/
open Tearing
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
local notation "⟪" x ", " y "⟫" => inner ℂ x y

def flip (U : HH) := HH.mk (HH.p1 U) (-HH.p2 U)
@[simp] theorem flip_a (U : HH) : HH.p1 (flip U) = HH.p1 U := rfl
@[simp] theorem flip_g (U : HH) : HH.x (flip U) = -HH.x U := rfl
@[simp] theorem flip_E (k : ℝ) (U : HH) : E k (flip U) = E k U := by
  simp [E,nk2]
@[simp] theorem flip_N (k d : ℝ) (U : HH) : N k d (flip U) = N k d U := by
  simp [N,coord_eq]

theorem pair_flip (k : ℝ) (U : HH) :
    pair k U (flip U) = ((E k U - 2 * nk2 k (HH.x U) : ℝ) : ℂ) := by
  rw [pair_eq,flip_a,flip_g,Qs_self,← inner_LapOp,inner_neg_left,inner_LapOp,ipk_self,E]
  push_cast; ring

namespace Domain
variable {P k d l : ℝ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] (D : Domain P k X) {U : X}

def mode (d l : ℝ) (U : X) : HH :=
  HH.mk (D.flux U) (((l*d:ℝ):ℂ) • HH.p2 (D.j U))

@[simp] theorem mode_flux (U : X) : HH.p1 (D.mode d l U) = D.flux U := rfl
theorem mode_vel (U : X) : HH.x (D.mode d l U) = ((l*d:ℝ):ℂ) • D.disp U := rfl
theorem velocity_energy (d l : ℝ) (U : X) :
    nk2 k (HH.x (D.mode d l U)) = l^2 * (d^2 * nk2 k (D.disp U)) := by
  rw [mode_vel]
  simp only [nk2,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem weak (h : D.Kernel d l U) (W : X) :
    Q k (D.flux U) (D.flux W) + ((l/d^2:ℝ):ℂ) * ⟪D.gap W,D.gap U⟫ +
    ((P*l*d^4:ℝ):ℂ) * ⟪D.lap W,D.lap U⟫ +
    ((l^2*d^2:ℝ):ℂ) * ipk k (D.disp U) (D.disp W) = 0 := by
  have e := h W
  rw [pencil,BT,add_apply,add_apply,smul_apply,smul_apply,inner_add_right,inner_add_right,
    inner_smul_right,inner_smul_right,base_eq,first_eq,second_eq] at e
  push_cast at e ⊢
  linear_combination e

theorem flux_eqn (h : D.Kernel d l U) (a : H1) :
    Q k (D.flux U) a = -((l/d^2:ℝ):ℂ) * ⟪H1.toL2 a,D.gap U⟫ := by
  obtain ⟨W,hw,e⟩ := D.pure a
  have q := D.weak h W
  have z : D.disp W = 0 := by simp [disp,hw]
  rw [D.gap_eq W,z,show D.flux W = a by simp [flux,hw],e] at q
  simp only [map_zero,sub_zero,inner_zero_left,mul_zero,add_zero,← inner_LapOp] at q
  linear_combination q

theorem disp_eqn (h : D.Kernel d l U) (W : X) :
    ((l^2*d^2:ℝ):ℂ) * ipk k (D.disp U) (D.disp W) +
      ((P*l*d^4:ℝ):ℂ) * ⟪D.lap W,D.lap U⟫ =
    ((l/d^2:ℝ):ℂ) * ⟪mulL G (H1.toL2 (D.disp W)),D.gap U⟫ := by
  have e := D.weak h W
  rw [D.flux_eqn h,D.gap_eq W,inner_sub_left] at e
  linear_combination e

theorem sign_eq (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (h : D.Kernel d l U) :
    -E k (D.mode d l U) = l * (1/d^2*‖D.gap U‖^2 + P*d^4*‖D.lap U‖^2) := by
  rw [E,mode_flux,velocity_energy]
  have v := D.eq_zero hp hk hd h
  unfold cost at v
  linarith

theorem gap_ne (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (hl : 0 < l)
    (hu : U ≠ 0) (h : D.Kernel d l U) : D.gap U ≠ 0 := by
  intro e
  have hz := D.flux_eqn h (D.flux U)
  rw [Qs_self,e,inner_zero_right,mul_zero,Complex.ofReal_eq_zero] at hz
  have b := D.eq_zero hp hk hd h
  rw [cost,hz,e,norm_zero] at b
  have j : D.j U ≠ 0 := fun t => hu (D.inj (t.trans (map_zero _).symm))
  have f : 0 < nk2 k (D.disp U) := (mismatch_pos hk j).resolve_left
    (by change ¬0 < ‖D.gap U‖^2; simp [e])
  have r : 0 < l^2*(d^2*nk2 k (D.disp U)) := by positivity
  linarith [show 0 ≤ l*(1/d^2*(0:ℝ)^2+P*d^4*‖D.lap U‖^2) by positivity]

theorem negative (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (hl : 0 < l)
    (hu : U ≠ 0) (h : D.Kernel d l U) : E k (D.mode d l U) < 0 := by
  have z := norm_pos_iff.mpr (D.gap_ne hp hk hd hl hu h)
  rw [← neg_pos,D.sign_eq hp hk hd h]
  positivity

end Domain

def alpha (k : ℝ) (R U : HH) := pair k U (flip R) / pair k R (flip R)
def complement (k : ℝ) (R U : HH) := U - alpha k R U • R

theorem denominator {k : ℝ} {R : HH} (hr : E k R < 0) :
    -E k R ≤ ‖pair k R (flip R)‖ := by
  rw [pair_flip,Complex.norm_real,Real.norm_eq_abs]
  exact le_trans (by linarith [nk2_nonneg k (HH.x R)]) (neg_le_abs _)

theorem complement_orthogonal {k : ℝ} {R : HH} (hr : E k R < 0) (U : HH) :
    pair k (complement k R U) (flip R) = 0 := by
  have h := norm_pos_iff.mp ((neg_pos.mpr hr).trans_le (denominator hr))
  rw [complement,pair_sub,alpha,div_mul_cancel₀ _ h,sub_self]

theorem complement_bound {k d : ℝ} (hd : 0 < d) {R : HH} (hr : E k R < 0) (U : HH) :
    let Y := complement k R U
    0 ≤ E k Y ∧ (-E k R)*N k d Y ≤ 3*N k d R * E k Y := by
  obtain ⟨p,b⟩ := positive hd (show E k (flip R) < 0 by simpa) _
    (complement_orthogonal hr U)
  rw [flip_E,coord_eq,flip_a] at b
  refine ⟨p,b.trans (mul_le_mul_of_nonneg_right ?_ p)⟩
  have e := (abs_le.mp (E_abs k hd R)).1
  rw [N,coord_eq] at e ⊢
  linarith

end Stagnation.Grow
