import Stagnation.Grow.LowerRoot
import Stagnation.All.Differentiated
import Tearing.OpT

/-! Weak graph of the auxiliary frozen generator. Only the derivative
of the mass operator is needed to use this graph on time averages. -/
open Tearing Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation.Grow
local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem V_smooth : C1b V All.Vx := by
  convert All.qC1 0 using 1 <;> funext x <;> simp [All.q,All.qx,Comoving.r,Comoving.time]

def fieldMap (d : ℝ) : H10 →L[ℂ] H1 :=
  ((1/d^3:ℝ):ℂ) • (mH G (deriv G)).comp H10.subtypeL

theorem fieldMap_eq (d : ℝ) (g : H10) :
    fieldMap d g = ((1/d^3:ℝ):ℂ) • mulH smoothG g := by
  rw [fieldMap,smul_apply,ContinuousLinearMap.comp_apply,mH_eq smoothG]; rfl

def drive (k d : ℝ) : H1 →L[ℂ] H10 :=
  -(Comoving.inverse H10 (k^2)).comp ((fieldMap d).adjoint.comp (QOp k))

theorem inverse_form {k : ℝ} (hk : 0 < k) (u v : H10) :
    ipk k (Comoving.inverse H10 (k^2) u : H1) v = ⟪v,u⟫ := by
  have e := Comoving.elliptic_form H10 (k^2) (Comoving.inverse H10 (k^2) u) v
  rw [Comoving.inverse_eq H10 (sq_pos_of_pos hk),Complex.ofReal_pow] at e
  exact e.symm

theorem drive_eq {k : ℝ} (hk : 0 < k) (d : ℝ) (a : H1) (g : H10) :
    ipk k (drive k d a : H1) g = -Q k a (fieldMap d g) := by
  rw [drive,neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Submodule.coe_neg,← inner_LapOp,map_neg,inner_neg_right,inner_LapOp,inverse_form hk,
    ContinuousLinearMap.adjoint_inner_right,inner_QOp]

def lost (k d : ℝ) (U V : HH) : H10 := drive k d (HH.p1 U) - HH.p2 V

structure Graph (P k d : ℝ) (U V : HH) : Prop where
  flux : ∀ a : H1, Q k (HH.p1 U) a =
    ⟪H1.toL2 a,H1.toL2 (fieldMap d (HH.p2 U) - HH.p1 V)⟫
  vel : ∀ g : H10, (P:ℂ)*ipk k (HH.x U) g =
    ⟪H1.toL2 (g:H1),H1.toL2 (lost k d U V)⟫

namespace Graph
variable {P k d s : ℝ} {U U' V V' : HH}

theorem sub_smul (h : Graph P k d U V) (g : Graph P k d U' V') (a : ℂ) :
    Graph P k d (U-a • U') (V-a • V') := by
  constructor
  · intro x
    simp only [← inner_QOp,map_sub,map_smul,inner_sub_right,inner_smul_right]
    rw [inner_QOp,inner_QOp,h.flux,g.flux,map_sub,map_sub,inner_sub_right,inner_sub_right]
    ring
  intro x
  have b := h.vel x
  have c := g.vel x
  simp only [lost,Submodule.coe_sub,map_sub,inner_sub_right] at b c
  simp only [lost,map_sub,map_smul,Submodule.coe_sub,Submodule.coe_smul_of_tower,
    inner_sub_right,inner_smul_right,ipk_sub_left,ipk_smul_left]
  linear_combination b - a*c

theorem transfer (hk : 0 < k) (h : Graph P k d U V) (g : Graph P k d U' V') :
    pair k V (flip U') = pair k U (flip V') := by
  have a : Q k (HH.p1 V) (HH.p1 U') =
      Q k (fieldMap d (HH.p2 U)) (HH.p1 U') - Q k (HH.p1 U)
        (fieldMap d (HH.p2 U')-HH.p1 V') := by
    rw [h.flux,← Qs_conj,g.flux,← Qs_conj _ (HH.p1 U'),g.flux]
    simp only [map_sub,inner_sub_left,inner_sub_right,inner_conj_symm]; ring
  have b : ipk k (HH.x U) (lost k d U' V') = ipk k (lost k d U V) (HH.x U') := by
    have z := h.vel (lost k d U' V')
    have y := congrArg (starRingEnd ℂ) (g.vel (lost k d U V))
    rw [map_mul,Complex.conj_ofReal,ipk_conj,inner_conj_symm] at y
    by_cases e : P = 0
    · have f {W Z : HH} (r : Graph P k d W Z) : lost k d W Z = 0 := by
        have t := r.vel (lost k d W Z)
        rw [e,Complex.ofReal_zero,zero_mul,eq_comm,inner_self_eq_zero] at t
        exact Subtype.ext (H1.toL2_injective (by rw [t]; simp))
      simp [f h,f g,ipk]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr e) (z.trans y.symm)
  have e : ipk k (HH.x V) (HH.x U') =
      -Q k (HH.p1 U) (fieldMap d (HH.p2 U')) - ipk k (lost k d U V) (HH.x U') := by
    rw [lost,Submodule.coe_sub,← inner_LapOp _ (_ - _),map_sub,inner_sub_right,
      inner_LapOp,inner_LapOp,HH.x_eq U',drive_eq hk,HH.x_eq V]; ring
  have f : ipk k (HH.x U) (HH.x V') =
      -Q k (fieldMap d (HH.p2 U)) (HH.p1 U') - ipk k (HH.x U) (lost k d U' V') := by
    rw [lost,Submodule.coe_sub,← inner_LapOp _ _ (_ - _),inner_sub_left,
      inner_LapOp,inner_LapOp,← ipk_conj _ (drive _ _ _ : H1),HH.x_eq U,drive_eq hk,map_neg,
      Qs_conj,HH.x_eq V']; ring
  have q (x y : H1) : ipk k x (-y) = -ipk k x y := by
    rw [← inner_LapOp,inner_neg_left,inner_LapOp]
  rw [pair_eq,pair_eq,flip_a,flip_a,flip_g,flip_g,q,q,e,f,b,a,← inner_QOp _ _ (_-_),
    inner_sub_left,inner_QOp,inner_QOp]
  ring

theorem flip_pair (k : ℝ) (U Z : HH) (s : ℝ) :
    pair k U (flip ((s:ℂ) • Z)) = (s:ℂ)*pair k U (flip Z) := by
  rw [pair_eq,pair_eq,flip_a,flip_g,flip_a,flip_g,map_smul,map_smul,
    ← smul_neg,ipk_smul_right,← inner_QOp,inner_smul_left,
    Complex.conj_ofReal,inner_QOp,mul_add]

theorem left_eigen (hk : 0 < k) (h : Graph P k d U V)
    (g : Graph P k d U' ((s:ℂ) • U')) :
    pair k V (flip U') = (s:ℂ)*pair k U (flip U') := by
  exact (transfer hk h g).trans (flip_pair k U U' s)

theorem dissipative (hp : 0 ≤ P) (hk : 0 < k) (h : Graph P k d U V) :
    (pair k V U).re ≤ 0 := by
  let a := fieldMap d (HH.p2 U) - HH.p1 V
  let g := lost k d U V
  have b : 0 ≤ (ipk k (g:H1) (HH.x U)).re := by
    have e := h.vel g
    by_cases z : P = 0
    · rw [z,Complex.ofReal_zero,zero_mul,eq_comm,inner_self_eq_zero] at e
      have q : g = 0 := Subtype.ext (H1.toL2_injective (by rw [e]; simp))
      simp [q,ipk]
    have y := congrArg Complex.re e
    rw [Complex.re_ofReal_mul,Comoving.re_self] at y
    rw [← ipk_conj,Complex.conj_re]
    exact nonneg_of_mul_nonneg_right (y.ge.trans' (sq_nonneg _)) (lt_of_le_of_ne hp (Ne.symm z))
  have z := h.flux a
  change Q k (HH.p1 U) a = ⟪H1.toL2 a,H1.toL2 a⟫ at z
  have t : (Q k (HH.p1 U) (fieldMap d (HH.p2 U)) - Q k (HH.p1 U) (HH.p1 V)).re =
      ‖H1.toL2 a‖^2 := by
    rw [← inner_QOp,← inner_QOp,← inner_sub_left,inner_QOp,z,Comoving.re_self]
  have e : ipk k (g:H1) (HH.x U) =
      -Q k (HH.p1 U) (fieldMap d (HH.p2 U)) - ipk k (HH.x V) (HH.x U) := by
    rw [show (g:H1) = drive k d (HH.p1 U) - (HH.p2 V:H1) by rfl,
      ← inner_LapOp,map_sub,inner_sub_right,inner_LapOp,HH.x_eq U,drive_eq hk,inner_LapOp]; rfl
  rw [e,Complex.sub_re,Complex.neg_re] at b
  rw [Complex.sub_re] at t
  rw [pair_eq,Complex.add_re,← Qs_conj,Complex.conj_re]
  linarith only [t,b,sq_nonneg ‖H1.toL2 a‖]

end Graph
end Stagnation.Grow
