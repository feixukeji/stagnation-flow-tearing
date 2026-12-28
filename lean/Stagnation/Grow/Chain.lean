import Stagnation.Grow.Step

/-! Equal-length subdivisions. The cost per step is independent of
the maximum length. The exit cone only uses the final step. -/
open Set
noncomputable section
namespace Stagnation.Grow
variable {C D L M T ε : ℝ} {X Z F : ℝ → ℝ} {I : ℝ → Prop}

structure Chain (C D L ε M T : ℝ) (X Z F : ℝ → ℝ) (I : ℝ → Prop) : Prop where
  nonneg : ∀ t ≥ 0, 0 ≤ X t
  energy : ∀ t ≥ 0, -Z t ≤ X t
  entry : ∀ t ≥ 0, Z t ≤ 0 → I t
  base : F 0 = 0
  step : ∀ t ≥ 0, ∀ u ≥ 0, t+u ≤ T → M*u ≤ L →
    Step C (F (t+u)-F t-ε*M*u) (F (t+u)-F t+ε*M*u)
      (X t) (X (t+u)) (Z (t+u)) (D ≤ M*u ∧ I t)

namespace Chain

theorem iterate (h : Chain C D L ε M T X Z F I) {u : ℝ} (hu : 0 ≤ u)
    (hl : M*u ≤ L) (n : ℕ) (ht : (n:ℝ)*u ≤ T) :
    X (n*u) ≤ Real.exp (n*C+F (n*u)+ε*M*(n*u))*X 0 ∧
    (D ≤ M*u → I 0 → Real.exp (F (n*u)-ε*M*(n*u)-n*C)*X 0 ≤ X (n*u) ∧ I (n*u) ∧
      (0 < n → X (n*u) ≤ Real.exp (2*C)*(-Z (n*u)))) := by
  induction n with
  | zero => simp [h.base]
  | succ n ih =>
    have np : 0 ≤ (n:ℝ)*u := by positivity
    rw [Nat.cast_succ,add_mul,one_mul] at ht ⊢
    obtain ⟨a,b⟩ := ih (by linarith)
    have e := h.step _ np _ hu ht hl
    constructor
    · refine e.upper.trans ((mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc,← Real.exp_add]
      congr 2; ring
    intro p q
    obtain ⟨v,w,-⟩ := b p q
    obtain ⟨k,j⟩ := e.lower ⟨p,w⟩
    have r := h.energy _ (add_nonneg np hu)
    have z := (mul_nonneg (Real.exp_pos _).le (h.nonneg _ np)).trans k
    refine ⟨?_,h.entry _ (add_nonneg np hu) (neg_nonneg.mp z),fun _ => j⟩
    apply le_trans _ (k.trans r)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left v (Real.exp_pos _).le)
    rw [← mul_assoc,← Real.exp_add]
    exact le_of_eq (by congr 2; ring)

theorem result (h : Chain C D L ε M T X Z F I) (hc : 0 ≤ C) (hm : 0 < M)
    (hl : 0 < L) (hD : 0 < D) (hd : 2*D ≤ L) (he : C ≤ ε*L)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    X t ≤ Real.exp (F t + (C+2*ε*M*t)) * X 0 ∧
    (2*D ≤ M*t → I 0 → Real.exp (F t - (C+2*ε*M*t))*X 0 ≤ X t ∧
      X t ≤ Real.exp (2*C)*(-Z t)) := by
  let n := ⌊M*t/L⌋₊+1
  have n0 : 0 < n := Nat.succ_pos _
  have p : 0 < (n:ℝ) := by exact_mod_cast n0
  have t0 := ht.1
  have e : (n:ℝ) ≤ M*t/L+1 := by
    unfold n; push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have k : M*t ≤ L*n := by
    rw [mul_comm L,← div_le_iff₀ hl]
    unfold n; push_cast
    exact (Nat.lt_floor_add_one _).le
  let u := t/n
  have up : 0 ≤ u := by unfold u; positivity
  have s : n*u = t := mul_div_cancel₀ _ p.ne'
  have a : M*u ≤ L := by unfold u; rw [← mul_div_assoc,div_le_iff₀ p]; exact k
  have b : (n:ℝ)*C ≤ C+ε*M*t := by
    have y := mul_le_mul_of_nonneg_right e hc
    have r := mul_le_mul_of_nonneg_left he (show 0 ≤ M*t/L by positivity)
    rw [show M*t/L*(ε*L) = ε*M*t by field_simp] at r
    linarith
  obtain ⟨v,w⟩ := h.iterate up a n (s.le.trans ht.2)
  rw [s] at v w
  refine ⟨v.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (h.nonneg _ le_rfl)),fun long i => ?_⟩
  have d : D ≤ M*u := by
    unfold u; rw [← mul_div_assoc,le_div_iff₀ p]
    have r := mul_le_mul_of_nonneg_left e hD.le
    have f := mul_le_mul_of_nonneg_right hd (show 0 ≤ M*t/L by positivity)
    rw [mul_div_cancel₀ _ hl.ne'] at f
    linarith only [r,f,long]
  have z := w d i
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (h.nonneg 0 le_rfl)) z.1,z.2.2 n0⟩

end Chain
end Stagnation.Grow
