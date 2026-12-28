import Stagnation.All.Hardy

/-! At small Kt it is enough to penalize the localized L² norm of flux
with weight α². This gives an estimate continuous at K = 0 without
constructing a separate free heat solution. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.All

def localizer (α : ℝ) : Correction where
  op := fun _ => (-(α:ℂ)^2) • weight.comp weight
  dot := fun _ => 0
  cont := continuous_const
  dcont := continuous_const
  der := fun s _ => hasDerivAt_const _ _
  sym := by
    intro s u v
    simp only [smul_apply,ContinuousLinearMap.comp_apply,inner_smul_left,inner_smul_right,
      map_neg,map_pow,Complex.conj_ofReal]
    rw [weight_sym (weight u),← weight_sym u (weight v)]

abbrev Tear := Wave.Even × H10

variable {P S K T s t α : ℝ}

theorem localizer_inner (α s : ℝ) (u v : L2) :
    (⟪(localizer α).op s u,v⟫_ℂ).re =
      -(α^2) * (⟪weight u,weight v⟫_ℂ).re := by
  simp only [localizer,smul_apply,ContinuousLinearMap.comp_apply,inner_smul_left,
    map_neg,map_pow,Complex.conj_ofReal,weight_sym (weight u)]
  rw [← Complex.ofReal_pow,← Complex.ofReal_neg,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im]; ring

theorem local_energy (α S K s : ℝ) (x : Tear) :
    energy (localizer α) S K s x = total S K s x + (α*‖weight (val Wave.Even x.1)‖)^2 := by
  rw [energy,corrected,quad,re_swap,localizer_inner,re_self,total]
  ring

theorem local_cost (hα : α ∈ Ioc (0:ℝ) 1) (s b : ℝ) (x : Wave.Even) :
    cost (localizer α) b s x 0 ≤ (α*‖weight (val Wave.Even x)‖)^2 := by
  have ha := hα.1
  simp only [cost,localizer,smul_apply,ContinuousLinearMap.comp_apply,map_zero,add_zero,form,
    zero_apply,inner_zero_right,Complex.zero_re,mul_zero,zero_add,zero_div,
    sub_zero,norm_smul,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha.le]
  have h := mul_le_mul (show α^2 ≤ α by nlinarith [hα.2])
    (weight_le (weight (val Wave.Even x))) (norm_nonneg _) ha.le
  linarith only [pow_le_pow_left₀ (by positivity) h 2,sq_nonneg (α*‖weight (val Wave.Even x)‖)]

theorem local_cross (hα : α ∈ Ioc (0:ℝ) 1) (s : ℝ) (x : Wave.Even) (y : H10) :
    α*(⟪(pot s - (localizer α).op s) (val Wave.Even x),
      val Wave.Even (flux Wave.Even H10 s y)⟫_ℂ).re ≤
    30*β*(‖dx Wave.Even x‖^2 + ‖dx H10 y‖^2 + (α*‖weight (val Wave.Even x)‖)^2) := by
  have bp := β_pos
  have ha := hα.1
  have he : val Wave.Even (flux Wave.Even H10 s y) = field s (val H10 y) := by
    change H1.toL2 (flux Wave.Even H10 s y : H1) = _
    rw [flux_eq le_top,mulH_toL2,B_field]; rfl
  rw [sub_apply,inner_sub_left,Complex.sub_re,he,← cross_eq (Or.inr (le_refl H10) :
    Opposite Wave.Even H10),localizer_inner]
  let a := ‖dx Wave.Even x‖
  let b := ‖dx H10 y‖
  let d := ‖weight (val Wave.Even x)‖
  have f := (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ)
    (dx Wave.Even x) (slope s (val H10 y))).trans
    (mul_le_mul_of_nonneg_left ((slope_weight s _).trans
      (mul_le_mul_of_nonneg_left (hardy_zero y) (by positivity))) (norm_nonneg _)))
  have g := (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ)
    (dx H10 y) (slope s (val Wave.Even x))).trans
    (mul_le_mul_of_nonneg_left (slope_weight s _) (norm_nonneg _)))
  have l := (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ)
    (weight (val Wave.Even x)) (weight (field s (val H10 y)))).trans
    (mul_le_mul_of_nonneg_left ((field_weight s _).trans
      (mul_le_mul_of_nonneg_left (hardy_zero y) (by positivity))) (norm_nonneg _)))
  have u : α*(a*(β*10*(2*b))) ≤ a*(β*10*(2*b)) :=
    mul_le_of_le_one_left (by unfold a b; positivity) hα.2
  have v : α^2*(d*(β*4*(2*b))) ≤ d*(β*4*(2*b)) :=
    mul_le_of_le_one_left (by unfold d b; positivity) (pow_le_one₀ ha.le hα.2)
  have p : 20*a*b+18*(α*d)*b ≤ 30*(a^2+b^2+(α*d)^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (α*d-b),sq_nonneg b,sq_nonneg a,sq_nonneg (α*d)]
  have i := mul_le_mul_of_nonneg_left p bp.le
  have j := mul_le_mul_of_nonneg_left v ha.le
  dsimp only [a,b,d] at u i j
  linarith only [u,i,j,mul_le_mul_of_nonneg_left f ha.le,
    mul_le_mul_of_nonneg_left g ha.le,mul_le_mul_of_nonneg_left l (pow_nonneg ha.le 3)]

theorem local_bill (hs : 0 < S) (hk : 0 < K) (hα : α ∈ Ioc (0:ℝ) 1)
    (s : ℝ) (x : Tear) :
    bill (localizer α) S K s x 0 ≤
    (4 + 60*β*(K/α)) * energy (localizer α) S K s x := by
  have bp := β_pos
  have ha := hα.1
  have hc := c_pos hs hk s
  let E := energy (localizer α) S K s x
  have l : ‖dx Wave.Even x.1‖^2 + ‖dx H10 x.2‖^2 + (α*‖weight (val Wave.Even x.1)‖)^2 ≤ E := by
    simp only [E,local_energy,total,en]
    linarith only [mul_nonneg hc.le (sq_nonneg ‖val Wave.Even x.1‖),
      mul_nonneg hc.le (sq_nonneg ‖val H10 x.2‖)]
  have e := le_trans (by positivity) l
  have a := (local_cross hα s x.1 x.2).trans (mul_le_mul_of_nonneg_left l (by positivity))
  have r := r_pos s
  have h : 0 ≤ coupling K s := by unfold coupling; positivity
  have i := (mul_le_mul_of_nonneg_left a h).trans
    (mul_le_mul_of_nonneg_right (coupling_le hk s) (by positivity))
  rw [bill,add_mul,show 60*β*(K/α)*energy (localizer α) S K s x =
    60*β*K*E/α by unfold E; ring]
  rw [← sub_le_iff_le_add',le_div_iff₀ ha]
  have j : 2*(cost (localizer α) (c S K s) s x.1 0 + 2*en (c S K s) x.2) ≤
      4*energy (localizer α) S K s x := by
    rw [local_energy,total]
    linarith only [local_cost hα s (c S K s) x.1,en_nonneg hc.le x.1,
      sq_nonneg (α*‖weight (val Wave.Even x.1)‖)]
  linarith only [i,mul_le_mul_of_nonneg_right j ha.le]

end Stagnation.All
