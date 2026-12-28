import Stagnation.Grow.Lower

/-! Compactness bounds for the nonpositive sublevel. The choice of a
fixed positive test λ suffices by strict monotonicity of the minimum. -/
open Set Filter Topology Tearing
open scoped ComplexConjugate
noncomputable section
namespace Stagnation.Grow

def energySum (P l m a b c e : ℝ) := m + a + l*b + l^2*c + P*l*e

theorem energy_bound {P l C : ℝ} (hp : 0 ≤ P) (hl : 0 < l) (hc : 0 < C) :
    ∃ B > 0, ∀ m a b c e : ℝ, 0 ≤ m → 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e →
      (P = 0 → e = 0) → energySum P l m a b c e ≤ C →
      m ≤ B ∧ a ≤ B ∧ b ≤ B ∧ c ≤ B ∧ e ≤ B := by
  let y := if P = 0 then 1 else P*l
  have hy : 0 < y := by
    unfold y
    split
    · exact one_pos
    · exact mul_pos (lt_of_le_of_ne hp (Ne.symm (by assumption))) hl
  let B := C + C/l + C/l^2 + C/y
  refine ⟨B,by unfold B; positivity,fun m a b c e hm ha hb hq he z h => ?_⟩
  have w : y*e = P*l*e := by unfold y; split <;> simp_all only [z, mul_zero]
  unfold energySum at h
  rw [← w] at h
  have t := mul_nonneg hl.le hb
  have v := mul_nonneg (sq_nonneg l) hq
  have f := mul_nonneg hy.le he
  have j : b ≤ C/l := (le_div_iff₀ hl).mpr (by linarith)
  have i : c ≤ C/l^2 := (le_div_iff₀ (sq_pos_of_pos hl)).mpr (by linarith)
  have k : e ≤ C/y := (le_div_iff₀ hy).mpr (by linarith)
  unfold B
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

def scaledCost (P l d k : ℝ) (U : HH) (v : H1) :=
  energySum P l (k^2*‖H1.toL2 (HH.p1 U)‖^2/d) (rest (HH.p1 U)/d)
    (‖wcoord d (mismatch U)‖^2) (‖qcoord d (HH.x U)‖^2) (‖rcoord d v‖^2)

structure Trial (P l d k : ℝ) (U : HH) (v : H1) : Prop where
  dp : 0 < d
  one : A (HH.p1 U) = 1
  inv : P = 0 → v = 0
  visc : P ≠ 0 → H1.toL2 v = H1.d (HH.x U)
  cost : scaledCost P l d k U v ≤ 2*(p (HH.p1 U)/d).re

namespace Domain
variable {P k l d : ℝ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] (D : Domain P k X)

theorem trial (reg : Regular D) (hp : 0 ≤ P) (hd : 0 < d) (hl : 0 < l)
    {U : X} (h : D.mean U = 1) (e : D.cost d l U ≤ 0) :
    ∃ v, Trial P l d k (D.j U) v := by
  obtain ⟨v,i,j,b⟩ := reg U
  refine ⟨v,hd,h,i,j,?_⟩
  rw [D.cost_bulk,h,mul_one,Complex.conj_re] at e
  rw [scaledCost,energySum,qcoord_sq hd,rcoord_sq hd,wcoord_sq hd,Complex.div_ofReal_re]
  change k^2*‖H1.toL2 (D.flux U)‖^2/d + rest (D.flux U)/d +
    l*(1/d^2*‖D.gap U‖^2/d) + l^2*(d*‖H1.d (D.disp U)‖^2) +
    P*l*(d^3*‖H1.d v‖^2) ≤ 2*((p (D.flux U)).re/d)
  apply le_of_mul_le_mul_right _ hd
  unfold bulk nk2 at e
  simp only [add_mul,mul_assoc,div_mul_cancel₀ _ hd.ne']
  linarith only [e,mul_le_mul_of_nonneg_left b (show 0 ≤ P*l*d^4 by positivity),
    show 0 ≤ l^2*d^2*k^2*‖H1.toL2 (D.disp U)‖^2 by positivity]

end Domain

structure Bounded (C d k : ℝ) (U : HH) (v : H1) : Prop where
  trace : ‖p (HH.p1 U)/d‖ ≤ C
  derivative : ‖rescale d (H1.d (err (HH.p1 U)))‖^2 ≤ C
  mass : k^2*‖H1.toL2 (HH.p1 U)‖^2/d ≤ C
  outer : rest (HH.p1 U)/d ≤ C
  gap : ‖wcoord d (mismatch U)‖^2 ≤ C
  vel : ‖qcoord d (HH.x U)‖^2 ≤ C
  lap : ‖rcoord d v‖^2 ≤ C

theorem sublevel {P l : ℝ} (hp : 0 ≤ P) (hl : 0 < l) :
    ∃ C > 0, ∃ δ > 0, ∀ d ∈ Ioc (0:ℝ) δ, ∀ k : ℝ,
      ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (D : Domain P k X), Regular D → ∀ U, D.mean U = 1 → D.cost d l U ≤ 0 →
      ∃ v, Trial P l d k (D.j U) v ∧ Bounded C d k (D.j U) v := by
  obtain ⟨F,hF,δ,hδ,z⟩ := pencil_trace hl
  let M := 8*F^2+8*F+3
  have mp : 0 < M := by unfold M; linarith [sq_nonneg F]
  obtain ⟨B,hB,e⟩ := energy_bound hp hl (show 0 < 2*√M by positivity)
  obtain ⟨H,hH,f⟩ := err_bound
  let C := √M + H*(B+M) + B
  have h := one_pos.trans_le hH
  refine ⟨C,by unfold C; positivity,min δ 1,lt_min hδ one_pos,?_⟩
  intro d hd k X _ _ _ D reg U hu he
  have dp := hd.1
  obtain ⟨v,t⟩ := D.trial reg hp dp hl hu he
  have s := D.size_of_trace hp dp hl.le hF he hu
    (z d ⟨dp,(le_min_iff.mp hd.2).1⟩ l le_rfl hp D U)
  have r : N k d (D.mode d l U) ≤ M*d := s
  rw [N_eq k dp,Domain.mode_flux] at r
  let u := HH.p1 (D.j U)
  have y : ‖p u‖^2/d ≤ M*d := by
    change ‖p (D.flux U)‖^2/d ≤ M*d
    linarith [rest_nn (D.flux U),nk2_nonneg k (HH.x (D.mode d l U)),
      show 0 ≤ k^2*‖H1.toL2 (D.flux U)‖^2+d*‖A (D.flux U)‖^2 by positivity]
  have x : ‖p u/d‖ ≤ √M := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg dp.le,div_pow,div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ dp).mp y]
  have r0 : 0 ≤ rest u/d := div_nonneg (rest_nn _) dp.le
  have q : scaledCost P l d k (D.j U) v ≤ 2*√M := t.cost.trans
    (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans x) (by norm_num))
  obtain ⟨m,a,b,c,j⟩ := e _ _ _ _ _ (by positivity) r0 (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (by intro p; rw [rcoord_sq dp,t.inv p,map_zero,norm_zero]; simp) q
  have l : ‖rescale d (H1.d (err u))‖^2 ≤ H*(B+M) := by
    rw [rescale_sq dp]
    refine (div_le_div_of_nonneg_right (f u) dp.le).trans ?_
    rw [mul_div_assoc,add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add a
      (y.trans (mul_le_of_le_one_right mp.le (le_min_iff.mp hd.2).2))) h.le
  have cb : B ≤ C := by unfold C; exact le_add_of_nonneg_left (by positivity)
  exact ⟨v,t,x.trans (by unfold C; linarith [show 0 ≤ H*(B+M) by positivity]),
    l.trans (by unfold C; linarith [Real.sqrt_nonneg M]),m.trans cb,a.trans cb,b.trans cb,
    c.trans cb,j.trans cb⟩

end Stagnation.Grow
