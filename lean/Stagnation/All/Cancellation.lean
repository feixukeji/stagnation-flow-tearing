import Stagnation.All.Multipliers

/-! The cancellation holds on the form domain, before applying any regularization
in time. The vanishing boundary product is the only parity restriction. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.All

def Bxx (s x : ℝ) := -(r s^2*V (r s*x) * Comoving.B s x)

theorem Bx_C1 (s : ℝ) : C1b (Bx s) (Bxx s) := by
  have h : Continuous (Bxx s) :=
    ((continuous_const.mul (V_cont.comp (continuous_const.mul continuous_id))).mul
      (B_C1 s).cont).neg
  refine ⟨(B_C1 s).bm',BddM.of_continuous h ?_,(B_C1 s).cont',h,?_⟩
  · refine ⟨r s^2*11*(β*4),fun x hx => ?_⟩
    have p := mul_pos (r_pos s) hx
    rw [Bxx,abs_neg,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),Comoving.B,F,abs_mul,
      abs_of_pos β_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (V_le p.le) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (G_le_four p) β_pos.le) (by have := β_pos; positivity)
      (by positivity)
  intro x hx
  rw [funext (Bx_eq s)]
  refine (((G_second (r s*x)).comp x ((hasDerivAt_id' x).const_mul (r s))).const_mul
    (β*r s)).congr_deriv ?_
  rw [← ddG_eq,V_mul _ (mul_pos (r_pos s) hx),Bxx,Comoving.B,F]
  ring

theorem Bxx_field (s : ℝ) (v : L2) :
    mulL (Bxx s) v = -pot s (field s v) := by
  apply Lp.ext
  filter_upwards [mulL_ae (Bx_C1 s).bm' v,Lp.coeFn_neg (pot s (field s v)),
    pot_ae s (field s v),field_value s v] with x a b c d
  rw [a,b,Pi.neg_apply,c,d,Bxx,Comoving.B]; push_cast; ring

def Opposite (X Y : Submodule ℂ H1) := X ≤ H10 ∨ Y ≤ H10

variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]

theorem cross_eq (h : Opposite X Y) (s : ℝ) (x : X) (y : Y) :
    (⟪dx X x,slope s (val Y y)⟫_ℂ).re + (⟪dx Y y,slope s (val X x)⟫_ℂ).re =
      (⟪pot s (val X x),field s (val Y y)⟫_ℂ).re := by
  have b : conj (H1.f x 0) * H1.f (mulH (Bx_C1 s) y) 0 = 0 := by
    rw [mulH_f _ _ le_rfl]
    rcases h with h|h
    · simp [mem_H10.mp (h x.2)]
    simp [mem_H10.mp (h y.2)]
  have e := H1.ibp_inner (mulH (Bx_C1 s) y) x
  rw [b,neg_zero,mulH_toL2,mulH_dL2,Bxx_field,inner_add_right,inner_neg_right,
    ← mulL_symm (Bx_C1 s).bm (H1.toL2 x) (H1.d y),Comoving.B_slope] at e
  have t := congrArg Complex.re e
  rw [Complex.add_re,Complex.add_re,Complex.neg_re,Complex.zero_re,
    ← pot_sym,← inner_conj_symm (slope s (H1.toL2 x)),Complex.conj_re] at t
  change (⟪H1.d x,slope s (H1.toL2 y)⟫_ℂ).re +
      (⟪H1.d y,slope s (H1.toL2 x)⟫_ℂ).re =
      (⟪pot s (H1.toL2 x),field s (H1.toL2 y)⟫_ℂ).re
  linarith only [t]

theorem cancel (hX : H10 ≤ X) (h : Opposite X Y) (S K s : ℝ) (x : X) (y : Y) :
    form (c S K s) x (flux X Y s y) - (⟪y,force X Y S K s x⟫_ℂ).re =
      (⟪pot s (val X x),val X (flux X Y s y)⟫_ℂ).re := by
  rw [magnetic_cross hX,cross_eq h]
  have e : val X (flux X Y s y) = field s (val Y y) := by
    change H1.toL2 (flux X Y s y : H1) = _
    rw [flux_eq hX,mulH_toL2,B_field]; rfl
  rw [e]

theorem pot_bound (s : ℝ) (u : L2) : ‖pot s u‖ ≤ r s^2*11*‖u‖ := by
  apply L2.norm_le_of_ae (by positivity)
  filter_upwards [pot_ae s u,ae_μp_pos] with x e h
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (V_le (mul_pos (r_pos s) h).le) (sq_nonneg _)) (norm_nonneg _)

theorem potD_bound (s : ℝ) (u : L2) : ‖potD s u‖ ≤ r s^4*13022*‖u‖ := by
  rw [potD,sub_apply,smul_apply,smul_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ r s^4),Real.norm_of_nonneg (by positivity)]
  have h := mulL_norm_le (scaled_bdd bddV V_cont (time s)) (by norm_num : (0:ℝ) ≤ 11)
    (fun _ h => V_le (mul_pos (r_pos s) h).le) u
  have j := mulL_norm_le (scaled_bdd bddZ z_cont (time s)) (by norm_num : (0:ℝ) ≤ 13000)
    (fun _ h => z_bound (mul_pos (r_pos s) h)) u
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r s^4),
    mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ r s^4)]

end Stagnation.All
