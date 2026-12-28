import Stagnation.Energy

/-! The flux coupling is actual multiplication (for both parities).
The two highest-order magnetic terms cancel in physical energy. -/
open Set Filter Topology MeasureTheory Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Comoving

def B (s x : ℝ) := F (r s*x)
def Bx (s : ℝ) := deriv (B s)
theorem Bx_eq (s x : ℝ) : Bx s x = β*r s * deriv G (r s*x) := by
  have d := (F_deriv (r s*x)).comp x ((hasDerivAt_id' x).const_mul (r s))
  exact d.deriv.trans (by rw [dG_eq,F]; ring)

theorem B_C1 (s : ℝ) : C1b (B s) (Bx s) := by
  have a : Continuous (B s) := by
    unfold B F
    exact continuous_const.mul
      (G_cont.comp (continuous_const.mul continuous_id))
  have b : Continuous (Bx s) := by
    simp_rw [funext (Bx_eq s)]
    exact continuous_const.mul (dG_cont.comp (continuous_const.mul continuous_id))
  have h := β_pos
  have hr := r_pos s
  refine ⟨BddM.of_continuous a ⟨β*4,fun x hx => ?_⟩,
    BddM.of_continuous b ⟨β*r s*10,fun x hx => ?_⟩,a,b,fun x hx => ?_⟩
  · rw [B,F,abs_mul,abs_of_pos h]
    exact mul_le_mul_of_nonneg_left (G_le_four (mul_pos hr hx)) h.le
  · rw [Bx_eq,abs_mul,abs_of_pos (mul_pos h hr)]
    apply mul_le_mul_of_nonneg_left _ (mul_pos h hr).le
    have p := mul_pos hr hx
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg (r s*x)]))
      (dG_bound p.le)
  · exact ((F_deriv (r s*x)).comp x ((hasDerivAt_id' x).const_mul (r s))).differentiableAt.hasDerivAt

theorem B_field (s : ℝ) : mulL (B s) = field s := by
  ext u
  filter_upwards [mulL_ae (B_C1 s).bm u,field_value s u] with x a b using a.trans b.symm

theorem B_slope (s : ℝ) : mulL (Bx s) = slope s := by
  ext u
  filter_upwards [mulL_ae (B_C1 s).bm' u,slope_value s u] with x a b using a.trans b.symm

theorem slope_bound (s : ℝ) (u : L2) : ‖slope s u‖ ≤ β*r s*10*‖u‖ := by
  have b := β_pos; have h := r_pos s
  rw [slope,smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_assoc (β*r s) 10]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mulL_norm_le (scaled_bdd bddG' dG_cont _) (by norm_num)
  intro x hx
  have p := mul_pos (Real.exp_pos (-time s)) hx
  unfold scaled
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg (Real.exp (-time s)*x)]))
    (dG_bound p.le)

theorem field_symm (s : ℝ) (u v : L2) :
    (⟪u,field s v⟫_ℂ).re = (⟪v,field s u⟫_ℂ).re := by
  rw [← B_field,← mulL_symm (B_C1 s).bm,← inner_conj_symm,Complex.conj_re]

variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]

theorem flux_eq (hX : H10 ≤ X) (s : ℝ) (u : Y) :
    (flux X Y s u : H1) = mulH (B_C1 s) u := by
  have m : mulH (B_C1 s) u ∈ X := by
    apply hX
    rw [mem_H10,mulH_f (B_C1 s) _ le_rfl]
    simp [B,F]
  let z : X := ⟨_,m⟩
  have a : val X z = field s (val Y u) := by
    rw [← B_field]; exact mulH_toL2 (B_C1 s) u
  have b : dx X z = slope s (val Y u) + field s (dx Y u) := by
    rw [← B_slope,← B_field]; exact mulH_dL2 (B_C1 s) u
  suffices flux X Y s u = z by rw [this]
  apply ext_inner_left ℂ
  intro v
  rw [flux_form,inner_decomp,a,b,add_comm (slope _ _)]

theorem magnetic_cross (hX : H10 ≤ X) (S k s : ℝ) (x : X) (y : Y) :
    form (c S k s) x (flux X Y s y) - (⟪y,force X Y S k s x⟫_ℂ).re =
    (⟪dx X x,slope s (val Y y)⟫_ℂ).re + (⟪dx Y y,slope s (val X x)⟫_ℂ).re := by
  have a : val X (flux X Y s y) = field s (val Y y) := by
    change H1.toL2 (flux X Y s y : H1) = _
    rw [flux_eq hX,mulH_toL2,B_field]; rfl
  have b : dx X (flux X Y s y) = slope s (val Y y) + field s (dx Y y) := by
    change H1.d (flux X Y s y : H1) = _
    rw [flux_eq hX,mulH_dL2,B_field,B_slope]; rfl
  rw [form,a,b,force_form,inner_add_right,inner_sub_right,Complex.add_re,
    Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,field_symm s (dx X x),field_symm s (val X x)]
  ring
end Stagnation.Comoving
