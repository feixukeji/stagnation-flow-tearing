import Stagnation.All.Large

/-! A weighted estimate with a boundary term. The constant is uniform
in time, including in the comoving variable. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.All

def w (x : ℝ) := (1+|x|)⁻¹
def w' (x : ℝ) := -(w x)^2
def weight := mulL w

theorem w_pos (x : ℝ) : 0 < w x := by unfold w; positivity
theorem w_le (x : ℝ) : w x ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))

theorem wC1 : C1b w w' := by
  have c : Continuous w := ((continuous_const (y := (1:ℝ))).add continuous_abs).inv₀
    fun x => ne_of_gt (show 0 < 1+|x| by positivity)
  have d : Continuous w' := (c.pow 2).neg
  refine ⟨BddM.of_continuous c ⟨1,fun x _ => by rw [abs_of_pos (w_pos x)]; exact w_le _⟩,
    BddM.of_continuous d ⟨1,fun x _ => ?_⟩,c,d,fun x hx => ?_⟩
  · rw [w',abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (w_pos _).le (w_le _)
  have h : w =ᶠ[𝓝 x] (fun t => (1+t)⁻¹) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using by rw [w,abs_of_pos (mem_Ioi.mp ht)]
  refine ((((hasDerivAt_id' x).const_add 1).inv (by positivity)).congr_of_eventuallyEq h).congr_deriv ?_
  rw [w',h.eq_of_nhds]; field_simp

theorem weight_sym (u v : L2) : ⟪weight u,v⟫_ℂ = ⟪u,weight v⟫_ℂ := mulL_symm wC1.bm u v

theorem weight_le (v : L2) : ‖weight v‖ ≤ ‖v‖ :=
  (mulL_norm_le wC1.bm one_pos.le (fun x _ => by rw [abs_of_pos (w_pos x)]; exact w_le x)
    v).trans_eq (one_mul _)

theorem weight_d (v : L2) : mulL w' v = -weight (weight v) := by
  apply Lp.ext
  filter_upwards [mulL_ae wC1.bm' v,Lp.coeFn_neg (weight (weight v)),
    mulL_ae wC1.bm (weight v),mulL_ae wC1.bm v] with x a b c d
  change weight (weight v) x = _ at c
  change weight v x = _ at d
  rw [a,b,Pi.neg_apply,c,d,w']; push_cast; ring

theorem hardy (a : H1) :
    ‖weight (H1.toL2 a)‖^2 ≤ 2*‖H1.f a 0‖^2 + 4*‖H1.d a‖^2 := by
  have e := H1.ibp_inner (mulH wC1 a) a
  rw [mulH_f wC1 _ le_rfl,show w 0 = 1 by simp [w],Complex.ofReal_one,one_mul,
    mulH_toL2,mulH_dL2,weight_d,inner_add_right,inner_neg_right,← weight_sym,
    mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq] at e
  have v := congrArg Complex.re e
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,re_self] at v
  change (⟪H1.d a,weight (H1.toL2 a)⟫_ℂ).re +
    (-‖weight (H1.toL2 a)‖^2 + (⟪H1.toL2 a,weight (H1.d a)⟫_ℂ).re) =
    -‖H1.f a 0‖^2 at v
  rw [← weight_sym (H1.toL2 a) (H1.d a),re_swap (weight _)] at v
  have b := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (H1.d a) (weight (H1.toL2 a)))
  linarith only [b,v,sq_nonneg (‖weight (H1.toL2 a)‖ - 2*‖H1.d a‖)]

theorem hardy_zero (v : H10) : ‖weight (val H10 v)‖ ≤ 2*‖dx H10 v‖ := by
  have h := hardy v
  rw [mem_H10.mp v.2,norm_zero] at h
  apply le_of_sq_le_sq _ (by positivity)
  change ‖weight (H1.toL2 v)‖^2 ≤ (2*‖H1.d v‖)^2
  linarith only [h]

theorem sup_sq (a : H1) {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    k*‖H1.f a x‖^2 ≤ nk2 k a := by
  unfold nk2
  linarith only [mul_le_mul_of_nonneg_left (H1.f_norm_sq_le a hx) hk.le,
    sq_nonneg (‖H1.d a‖ - k*‖H1.toL2 a‖)]

theorem weight_initial {S K : ℝ} (hs : 0 < S) (hk : 0 < K) (a : Wave.Even) :
    sheet S K * ‖weight (val Wave.Even a)‖^2 ≤ 6*en (c S K 0) a := by
  have p := sheet_pos hs hk
  have e : c S K 0 = sheet S K ^ 2 := by simp [c_sheet,r,time]
  rw [e]
  change sheet S K * ‖weight (H1.toL2 a)‖^2 ≤ 6*nk2 (sheet S K) a
  rcases le_total (sheet S K) 1 with h|h
  · have t := sup_sq a p (le_refl 0)
    unfold nk2 at *
    linarith only [t,mul_le_mul_of_nonneg_left (hardy a) p.le,
      mul_le_mul_of_nonneg_right h (sq_nonneg ‖H1.d a‖),
      show 0 ≤ sheet S K ^ 2 * ‖H1.toL2 a‖^2 by positivity]
  have b := mul_le_mul (show sheet S K ≤ sheet S K^2 by nlinarith)
    (pow_le_pow_left₀ (norm_nonneg _) (weight_le (H1.toL2 a)) 2)
    (sq_nonneg _) (sq_nonneg _)
  unfold nk2
  linarith only [b,sq_nonneg ‖H1.d a‖,show 0 ≤ sheet S K ^ 2 * ‖H1.toL2 a‖^2 by positivity]

theorem slope_weight (s : ℝ) (u : L2) :
    ‖slope s u‖ ≤ β*10*‖weight u‖ := by
  have bp := β_pos
  apply L2.norm_le_of_ae (by positivity)
  rw [← Comoving.B_slope,weight]
  filter_upwards [ae_μp_pos,mulL_ae (B_C1 s).bm' u,mulL_ae wC1.bm u] with x hx a b
  have hp := mul_pos (r_pos s) hx
  rw [a,b,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (w_pos x),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Bx_eq,abs_mul,abs_of_pos (mul_pos bp (r_pos _)),w,abs_of_pos hx,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have p : r s * (1+x) ≤ (r s*x)^2 + 2 := by
    linarith [r_le s,sq_nonneg (r s*x-1/2)]
  have t := (mul_le_mul_of_nonneg_right p (abs_nonneg _)).trans (dG_bound hp.le)
  linarith only [mul_le_mul_of_nonneg_left t bp.le]

theorem field_weight (s : ℝ) (u : L2) :
    ‖weight (field s u)‖ ≤ β*4*‖weight u‖ := by
  have bp := β_pos
  apply L2.norm_le_of_ae (by positivity)
  unfold weight
  filter_upwards [ae_μp_pos,mulL_ae wC1.bm u,mulL_ae wC1.bm (field s u),field_value s u]
    with x hx a b e
  rw [a,b,e,mul_left_comm,norm_mul,Complex.norm_real,Real.norm_eq_abs,F,abs_mul,abs_of_pos bp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (G_le_four (mul_pos (r_pos _) hx)) bp.le) (norm_nonneg _)

end Stagnation.All
