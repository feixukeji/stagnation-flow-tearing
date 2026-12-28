import Stagnation.Grow.Remainder
import Stagnation.Grow.Vector

/-! Uniform trace control for a flux and an odd displacement.
The constant is independent of the sheet wavenumber and viscosity. -/
open Tearing Set
open scoped ComplexConjugate
noncomputable section
namespace Stagnation.Grow

theorem smoothG : C1b G (deriv G) :=
  ⟨Comoving.bddG,Comoving.bddG',G_cont,dG_cont,
    fun x _ => (G_deriv x).differentiableAt.hasDerivAt⟩

theorem local_G {x d : ℝ} (hx : 0 ≤ x) (h : x ≤ d) : ‖(G x:ℂ)‖ ≤ d := by
  rcases hx.eq_or_lt with rfl|e
  · simpa using h
  rw [Complex.norm_real,Real.norm_of_nonneg (G_pos e).le]
  exact (G_small hx).trans h

theorem trace_gap {d : ℝ} (hd : 0 < d) (U : HH) :
    ‖p (HH.p1 U)‖ ≤ (√d)⁻¹ * ‖mismatch U‖ + √d*‖H1.d (err (HH.p1 U))‖ +
      d*‖A (HH.p1 U)‖ + d*√d*‖H1.d (HH.x U)‖ := by
  let u := HH.p1 U
  let v := HH.x U
  let w := u - mulH smoothG v
  have eq : mismatch U = H1.toL2 w := by rw [mismatch_eq]; simp [w,u,v,mulH_toL2 smoothG]
  have q : p (err u) = p u := by simp [err]
  have a : ∀ x, 0 ≤ x → x ≤ d → ‖H1.f w x - p u‖ ≤
      √d*‖H1.d (err u)‖ + d*‖A u‖ + d*√d*‖H1.d v‖ := by
    intro x hx h
    have e : H1.f w x - p u =
        (H1.f (err u) x - H1.f (err u) 0 + (G x:ℂ)*A u) - G x * H1.f v x := by
      rw [← p_apply,q]
      unfold w err
      rw [H1.f_sub,H1.f_sub,H1.f_smul,profile_f hx,mulH_f smoothG v hx]; ring
    have z := H1.f_sub_zero_le v hx
    rw [mem_H10.mp (HH.x_mem U),sub_zero] at z
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((H1.f_sub_zero_le (err u) hx).trans ?_) ?_)) ?_)
    · gcongr
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (local_G hx h) (norm_nonneg _)
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (local_G hx h) (z.trans (by gcongr)) (norm_nonneg _) hd.le
  have b := mnL_pt hd w (p u) a
  rw [norm_sub_rev] at b
  rw [eq]
  linarith only [norm_le_norm_sub_add (p u) (mnL d (H1.toL2 w)),b,mnL_le hd (H1.toL2 w)]

private theorem square_four {p a b c d : ℝ} (hp : 0 ≤ p) (h : p ≤ a+b+c+d) :
    p^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [pow_le_pow_left₀ hp h 2,sq_nonneg (a-b),sq_nonneg (a-c),
    sq_nonneg (a-d),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem trace_sq {d : ℝ} (hd : 0 < d) (U : HH) :
    ‖p (HH.p1 U)‖^2/d ≤ 4*(1/d^2*‖mismatch U‖^2 + ‖H1.d (err (HH.p1 U))‖^2 +
      d*‖A (HH.p1 U)‖^2 + d^2*‖H1.d (HH.x U)‖^2) := by
  have h := square_four (norm_nonneg _) (trace_gap hd U)
  simp only [mul_pow,inv_pow,Real.sq_sqrt hd.le] at h
  refine (div_le_div_of_nonneg_right h hd.le).trans (le_of_eq ?_)
  field_simp

theorem trace_uniform :
    ∃ C ≥ 1, ∃ δ > 0, ∀ d ∈ Ioc (0:ℝ) δ, ∀ U : HH,
      ‖p (HH.p1 U)‖^2/d ≤ C*(rest (HH.p1 U) + d*‖A (HH.p1 U)‖^2 +
        1/d^2*‖mismatch U‖^2 + d^2*‖H1.d (HH.x U)‖^2) := by
  obtain ⟨C,hC,b⟩ := err_bound
  have cp := one_pos.trans_le hC
  refine ⟨8*C,by linarith,1/(8*C),by positivity,fun d hd U => ?_⟩
  have dp := hd.1
  have a : 8*C*d ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hd.2
  have m : 8*C*‖p (HH.p1 U)‖^2 ≤ ‖p (HH.p1 U)‖^2/d := by
    rw [le_div_iff₀ dp]
    linarith [mul_le_mul_of_nonneg_right a (sq_nonneg ‖p (HH.p1 U)‖)]
  linarith only [trace_sq dp U,m,b (HH.p1 U),mul_le_mul_of_nonneg_right hC
    (show 0 ≤ d*‖A (HH.p1 U)‖^2 + 1/d^2*‖mismatch U‖^2 +
      d^2*‖H1.d (HH.x U)‖^2 by positivity)]

namespace Domain
variable {P k d l : ℝ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] (D : Domain P k X)

def bulk (d l : ℝ) (U : X) :=
  rest (D.flux U) + k^2*‖H1.toL2 (D.flux U)‖^2 +
  l * (1/d^2*‖D.gap U‖^2 + P*d^4*‖D.lap U‖^2) +
  l^2 * (d^2 * nk2 k (D.disp U))

theorem cost_bulk (d l : ℝ) (U : X) :
    D.cost d l U = D.bulk d l U - 2*(conj (p (D.flux U))*D.mean U).re := by
  rw [cost,q_diagonal,bulk,mean_eq]; ring

theorem bulk_nn (hp : 0 ≤ P) (d : ℝ) (hl : 0 ≤ l) (U : X) : 0 ≤ D.bulk d l U := by
  have := rest_nn (D.flux U)
  have := nk2_nonneg k (D.disp U)
  unfold bulk; positivity

theorem mode_bound (hp : 0 ≤ P) (hd : 0 < d) (hl : 0 ≤ l) (U : X) :
    N k d (D.mode d l U) ≤ D.bulk d l U + ‖p (D.flux U)‖^2/d + d*‖D.mean U‖^2 := by
  rw [N_eq k hd,mode_flux,velocity_energy,bulk,mean_eq]
  linarith [show 0 ≤ l * (1/d^2*‖D.gap U‖^2 + P*d^4*‖D.lap U‖^2) by positivity]

theorem bulk_dominates {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hp : 0 ≤ P) (d : ℝ)
    (hl : a ≤ l) (U : X) :
    a^2 * (rest (D.flux U) + d*‖D.mean U‖^2 + 1/d^2*‖D.gap U‖^2 +
      d^2*‖H1.d (D.disp U)‖^2) ≤ D.bulk d l U + a^2*d*‖D.mean U‖^2 := by
  have lp := ha.trans_le hl
  have e : a^2 ≤ a := by nlinarith
  unfold bulk nk2
  linarith only [mul_le_mul_of_nonneg_right (e.trans ha') (rest_nn (D.flux U)),
    mul_le_mul_of_nonneg_right (e.trans hl) (by positivity : 0 ≤ 1/d^2*‖D.gap U‖^2),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hl 2)
      (by positivity : 0 ≤ d^2*‖H1.d (D.disp U)‖^2),
    show 0 ≤ k^2*‖H1.toL2 (D.flux U)‖^2 + l*P*d^4*‖D.lap U‖^2 +
      l^2*d^2*k^2*‖H1.toL2 (D.disp U)‖^2 by positivity]

end Domain

theorem pencil_trace {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ 1, ∃ δ > 0, ∀ d ∈ Ioc (0:ℝ) δ, ∀ l ≥ a, ∀ {P k : ℝ}, 0 ≤ P →
    ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (D : Domain P k X) (U : X),
    ‖p (D.flux U)‖^2/d ≤ C * (D.bulk d l U + d*‖D.mean U‖^2) := by
  obtain ⟨C,hC,δ,hδ,h⟩ := trace_uniform
  let b := min a 1
  have hb : 0 < b := lt_min ha one_pos
  have e : b ≤ 1 := min_le_right _ _
  have f : b^2 ≤ 1 := by nlinarith
  refine ⟨C/b^2,(one_le_div (by positivity)).mpr (f.trans hC),δ,hδ,?_⟩
  intro d hd l hl P k hp X _ _ _ D U
  have dp := hd.1
  have z := D.bulk_dominates hb e hp d ((min_le_left a 1).trans hl) U
  have t := mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ d*‖D.mean U‖^2)
  refine (h d hd (D.j U)).trans ?_
  rw [div_mul_eq_mul_div C,le_div_iff₀ (by positivity),mul_assoc C,mul_comm _ (b^2)]
  apply mul_le_mul_of_nonneg_left _ (one_pos.trans_le hC).le
  exact z.trans (add_le_add le_rfl (by linarith))

end Stagnation.Grow
