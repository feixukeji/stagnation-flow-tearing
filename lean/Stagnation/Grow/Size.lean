import Stagnation.Grow.Pairing

/-! Size and uniform negative energy of a normalized growing direction.
To see the sign quantitatively, test the flux equation on exp(-m x)
with m = ε/d. This also works for P = 0 and needs no subsequence
argument about the mismatch of a limiting minimizer. -/
open Tearing Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow

theorem exp_mass {m : ℝ} (hm : 0 < m) :
    ‖H1.toL2 (H1.expE hm)‖^2 = 1/(2*m) := by
  rw [L2.norm_sq,← (exp_w_int (by positivity : 0 < 2*m)).2]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [H1.ae_eq (H1.expE hm),ae_μp_pos] with x hv hx
  rw [hv,H1.expE_f _ hx.le,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Real.exp_nat_mul]
  congr 1; push_cast; ring

theorem exp_phys {k : ℝ} (hk : 0 < k) : nk2 k (H1.expE hk) = k := by
  let v := H1.expE hk
  have e : H1.d v = (-k:ℂ) • H1.toL2 v := by
    have q : (H1.d v : ℝ → ℂ) =ᵐ[μp] fun x => ((-k*Real.exp (-(k*x)):ℝ):ℂ) := H1.mk_d
    apply MeasureTheory.Lp.ext
    filter_upwards [q,MeasureTheory.Lp.coeFn_smul (-k:ℂ) (H1.toL2 v),H1.ae_eq v,ae_μp_pos]
      with x hq hs hv hx
    rw [hq,hs,Pi.smul_apply,hv,H1.expE_f _ hx.le]; push_cast; rfl
  rw [nk2,e,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,exp_mass]
  field_simp; ring

private theorem absorb_trace {r p d C : ℝ} (hd : 0 < d) (hC : 1 ≤ C)
    (hp : p^2/d ≤ C * (r + d)) (h : r ≤ 2*p) :
    r + p^2/d ≤ (8*C^2+8*C+2)*d := by
  have cp := one_pos.trans_le hC
  have g := mul_le_mul_of_nonneg_left h cp.le
  have a : p^2/d ≤ (4*C^2+2*C)*d := by
    rw [div_le_iff₀ hd] at hp ⊢
    linarith only [hp,mul_le_mul_of_nonneg_right g hd.le,sq_nonneg (p-2*C*d)]
  have e : 2*p ≤ p^2/d + d := by
    field_simp
    linarith [sq_nonneg (p-d)]
  linarith only [a,e,h,mul_nonneg cp.le hd.le,hd]

namespace Domain
variable {P k d l B C : ℝ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] (D : Domain P k X) {U : X}

theorem size_of_trace (hp : 0 ≤ P) (hd : 0 < d) (hl : 0 ≤ l) (hC : 1 ≤ C)
    (h : D.cost d l U ≤ 0) (hu : D.mean U = 1)
    (ht : ‖p (D.flux U)‖^2/d ≤ C*(D.bulk d l U + d*‖D.mean U‖^2)) :
    N k d (D.mode d l U) ≤ (8*C^2+8*C+3)*d := by
  rw [cost_bulk,hu,mul_one,Complex.conj_re] at h
  rw [hu,norm_one,one_pow,mul_one] at ht
  have a := absorb_trace hd hC ht (by linarith [Complex.re_le_norm (p (D.flux U))])
  have b := D.mode_bound hp hd hl U
  rw [hu,norm_one,one_pow] at b
  linarith

theorem R_le (d l : ℝ) (hd : d ∈ Ioc (0:ℝ) 1) (U : X) :
    R k (D.flux U) + ‖p (D.flux U)‖^2 ≤ N k d (D.mode d l U) := by
  have dp := hd.1
  have e : ‖p (D.flux U)‖^2 ≤ ‖p (D.flux U)‖^2/d := by
    rw [le_div_iff₀ dp]; exact mul_le_of_le_one_right (sq_nonneg _) hd.2
  rw [R,N_eq k dp,mode_flux]
  linarith [nk2_nonneg k (HH.x (D.mode d l U)),show 0 ≤ d*‖A (D.flux U)‖^2 by positivity]

theorem test_error (hd : d ∈ Ioc (0:ℝ) 1) (hu : D.mean U = 1)
    (hs : N k d (D.mode d l U) ≤ C*d)
    {m : ℝ} (hm : 0 < m) (hb : 0 < B)
    (b : R k (H1.expE hm) + ‖A (H1.expE hm)‖^2 ≤ B*(1+m)) :
    ‖Q k (D.flux U) (H1.expE hm) + 1‖^2 ≤ 2*(B*(1+m))*(C*d) := by
  have t : p (H1.expE hm) = 1 := by simp [p_apply,H1.expE_f _ le_rfl]
  have e := dual_error (by positivity : 0 < B*(1+m)) k (D.flux U) _ b
  rw [t,map_one,one_mul,← D.mean_eq,hu] at e
  exact e.trans (mul_le_mul_of_nonneg_left ((D.R_le d l hd U).trans hs) (by positivity))

theorem lower_pair (hd : d ∈ Ioc (0:ℝ) 1) (hu : D.mean U = 1)
    (hs : N k d (D.mode d l U) ≤ C*d)
    {m : ℝ} (hm : 0 < m) (hb : 0 < B)
    (b : R k (H1.expE hm) + ‖A (H1.expE hm)‖^2 ≤ B*(1+m))
    (e : 2*(B*(1+m))*(C*d) ≤ 1/4) :
    1/2 ≤ ‖Q k (D.flux U) (H1.expE hm)‖ := by
  have t := (D.test_error hd hu hs hm hb b).trans e
  have a := norm_le_norm_sub_add (1:ℂ) (-Q k (D.flux U) (H1.expE hm))
  rw [norm_one,sub_neg_eq_add,add_comm (1:ℂ),norm_neg] at a
  nlinarith

theorem neg_test (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (hl : 0 < l)
    (h : D.Kernel d l U) {m : ℝ} (hm : 0 < m)
    (e : 1/2 ≤ ‖Q k (D.flux U) (H1.expE hm)‖) :
    m*d^2 ≤ 2*l*(-E k (D.mode d l U)) := by
  rw [D.flux_eqn h,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at e
  have a := e.trans (mul_le_mul_of_nonneg_left
    (norm_inner_le_norm _ _) (by positivity))
  have b := pow_le_pow_left₀ (by norm_num) a 2
  rw [mul_pow,mul_pow,exp_mass] at b
  have v : m*d^4 ≤ 2*l^2*‖D.gap U‖^2 := by
    field_simp at b
    linarith only [b]
  rw [D.sign_eq hp hk hd h]
  field_simp
  linarith only [v,show 0 ≤ P*l^2*d^6*‖D.lap U‖^2 by positivity]

end Domain

theorem vector_size {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C ≥ 1, ∃ c > 0, ∃ δ > 0, ∀ d ∈ Ioc (0:ℝ) δ, ∀ l ∈ Icc a b,
    ∀ {P k : ℝ}, 0 ≤ P → ∀ hk : 0 < k, k ≤ 1 →
    ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (D : Domain P k X) (U : X), D.mean U = 1 → D.Kernel d l U →
      N k d (D.mode d l U) ≤ C*d ∧ c*d ≤ -E k (D.mode d l U) ∧
      1/2 ≤ ‖Q k (D.flux U) (H1.expE hk)‖ := by
  obtain ⟨F,hF,δ,hδ,t⟩ := pencil_trace ha
  obtain ⟨B,hB,w⟩ := test_bound
  let C := 8*F^2+8*F+3
  have hC : 1 ≤ C := by unfold C; linarith [sq_nonneg F]
  have cp := one_pos.trans_le hC
  have bp := one_pos.trans_le hB
  have b0 := ha.trans_le hab
  let r := 1/(16*B*C)
  have rp : 0 < r := by unfold r; positivity
  have re : 16*B*C*r = 1 := by unfold r; field_simp
  refine ⟨C,hC,r/(2*b),by positivity,min δ (min 1 r),lt_min hδ (lt_min one_pos rp),?_⟩
  intro d hd l hl P k hp hk hk1 X _ _ _ D U hu h
  have dp := hd.1
  have lp := ha.trans_le hl.1
  obtain ⟨f,g⟩ := le_min_iff.mp (le_min_iff.mp hd.2).2
  have u := D.size_of_trace hp dp lp.le hF (D.eq_zero hp hk dp h).le hu
    (t d ⟨dp,(le_min_iff.mp hd.2).1⟩ l hl.1 hp D U)
  have m : 1 ≤ r/d := (one_le_div dp).mpr g
  have mp := one_pos.trans_le m
  have small : ∀ x, x ≤ r/d → 2*(B*(1+x))*(C*d) ≤ 1/4 := by
    intro x hx
    have v := (le_div_iff₀ dp).mp hx
    linarith only [mul_le_mul_of_nonneg_left (add_le_add g v) (mul_pos bp cp).le,re]
  have z := D.lower_pair ⟨dp,f⟩ hu u mp bp (w k _ hk (hk1.trans m) mp) (small _ le_rfl)
  refine ⟨u,?_,D.lower_pair ⟨dp,f⟩ hu u hk bp (w k _ hk le_rfl hk) (small _ (hk1.trans m))⟩
  have e := D.neg_test hp hk dp lp h mp z
  rw [show r/d*d^2 = r*d by field_simp] at e
  have n := pos_of_mul_pos_right ((mul_pos rp dp).trans_le e) (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hl.2 n.le]

end Stagnation.Grow
