import Tearing.SupC

/-! Half-line layer in derivative coordinates. The four L² coordinates are
Φ' - 1, Φ - X v, v', v''. At P = 0 the last coordinate is fixed to zero
and imposes no regularity on v'. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation

@[ext] structure Layer (P : ℝ) where
  p : ℂ
  g : L2
  w : L2
  q : L2
  r : L2
  flux : ∀ᵐ x ∂μp, w x = p + x + prim g x - x * prim q x
  visc : P ≠ 0 → ∃ c : ℂ, ∀ᵐ x ∂μp, q x = c + prim r x
  invisc : P = 0 → r = 0

variable {P l : ℝ}

namespace Layer

def cost (l : ℝ) (U : Layer P) :=
  -2 * U.p.re + ‖U.g‖ ^ 2 + l * ‖U.w‖ ^ 2 + l ^ 2 * ‖U.q‖ ^ 2 + P*l*‖U.r‖ ^ 2

def Φ (U : Layer P) (x : ℝ) : ℂ := U.p + x + prim U.g x
def v (U : Layer P) (x : ℝ) : ℂ := prim U.q x

theorem cost_eq (U : Layer P) (l : ℝ) :
    cost l U = -2 * U.p.re + ∫ x in Ioi (0:ℝ), (‖U.g x‖ ^ 2 +
      l * ‖U.Φ x - x * U.v x‖ ^ 2 + l ^ 2 * ‖U.q x‖ ^ 2 + P*l*‖U.r x‖ ^ 2) := by
  have i := sq_intA (L2.memLp U.g)
  have j := (sq_intA (L2.memLp U.w)).const_mul l
  have k := (sq_intA (L2.memLp U.q)).const_mul (l^2)
  have m := (sq_intA (L2.memLp U.r)).const_mul (P*l)
  have e : ∀ᵐ x ∂μp, U.w x = U.Φ x - x * U.v x := U.flux
  unfold cost
  erw [L2.norm_sq, L2.norm_sq, L2.norm_sq, L2.norm_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, add_assoc (-2 * _), add_assoc (-2 * _),
    add_assoc (-2 * _), ← integral_add i j, ← integral_add (i.add j) k,
    ← integral_add ((i.add j).add k) m]
  congr 1
  apply integral_congr_ae
  filter_upwards [e] with x hx
  simp only [Pi.add_apply, hx]

theorem lower (hP : 0 ≤ P) (hl : 0 < l) (U : Layer P) :
    -Hd l ≤ cost l U := by
  let g := fun x => U.g x + 1
  have hg : MemLp (fun x => g x - 1) 2 μp := by simpa [g] using L2.memLp U.g
  have e : (fun x => (U.p + ∫ t in (0:ℝ)..x, g t) - x * ∫ t in (0:ℝ)..x, U.q t)
      =ᵐ[μp] U.w := by
    filter_upwards [U.flux, ae_μp_pos] with x hx h
    simp only [g, hx, prim_of_nonneg _ h.le,
      intervalIntegral.integral_add (L2.intInt U.g le_rfl h.le) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    ring
  let V : InPair 1 := ⟨U.p, g, U.q, hg, L2.memLp _, (memLp_congr_ae e).2 (L2.memLp _)⟩
  have b := (Prop51 hl 1).1.2 (mem_range_self V)
  change -(Hd l * ‖(1:ℂ)‖^2) ≤ Jin l 1 V at b
  have i := sq_intA (L2.memLp U.g)
  have j := (sq_intA (L2.memLp U.w)).const_mul l
  have k := (sq_intA (L2.memLp U.q)).const_mul (l^2)
  have t : Jin l 1 V = -2 * U.p.re + (‖U.g‖^2 + l*‖U.w‖^2 + l^2*‖U.q‖^2) := by
    unfold Jin
    erw [L2.norm_sq, L2.norm_sq, L2.norm_sq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add i j, ← integral_add (i.add j) k]
    congr 1
    · simp [InPair.Φ, V]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    simp only [Pi.add_apply, InPair.Φ, InPair.v, V, ← hx]
    simp [g]
  rw [t, norm_one, one_pow, mul_one] at b
  unfold cost
  linarith [show 0 ≤ P*l*‖U.r‖^2 by positivity]

/-- The explicit inviscid minimizer has v'' in L². It can be used as
a trial function at every positive viscosity, independently of λ. -/
theorem trial (P : ℝ) (hl : 0 < l) :
    ∃ U : Layer P, cost l U - P*l*‖U.r‖^2 = -Hd l := by
  obtain ⟨K, hK, hB⟩ := inner_bounds hl le_rfl
  have B := hB l le_rfl le_rfl
  obtain ⟨mg, mw, mq⟩ := B.mem hl
  let a := fun x => -(x * wi l x) / l
  have ca : Continuous a := ((continuous_id.mul (wi_cont hl)).neg).div_const _
  have ma : MemLp (fun x => (a x : ℂ)) 2 μp := by
    refine memLp_of_bound ca (K := 2*K/l) fun x hx => ?_
    unfold a
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hx, abs_of_pos hl, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hl.le
    calc
      _ = ((1+x)*x)*|wi l x| := by ring
      _ ≤ 2*(1+x^2)^2*|wi l x| :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (x-1), sq_nonneg (x^2)]) (abs_nonneg _)
      _ ≤ _ := by linarith [B.w_le x hx]
  let g := mg.toLp _
  let q := mq.toLp _
  let w := mw.toLp _
  let r : L2 := if P = 0 then 0 else ma.toLp _
  have eg : ∀ x ≥ 0, prim g x = ((gi l x + Hd l : ℝ) : ℂ) - wi l 0 := by
    intro x hx
    rw [prim_congr mg.coeFn_toLp, prim_of_nonneg _ hx, gi_cast hl]; ring
  have eq : ∀ x ≥ 0, prim q x = (Vi l x : ℂ) := by
    intro x hx
    rw [prim_congr mq.coeFn_toLp, prim_of_nonneg _ hx, Vi_cast hl]
  have ew : ∀ᵐ x ∂μp, w x = (wi l 0 : ℂ) + x + prim g x - x * prim q x := by
    filter_upwards [mw.coeFn_toLp, ae_μp_pos] with x hw hx
    rw [hw, eg x hx.le, eq x hx.le]; unfold gi; push_cast; ring
  have er : P ≠ 0 → ∃ c : ℂ, ∀ᵐ x ∂μp, q x = c + prim r x := by
    intro h
    refine ⟨V1 l 0, ?_⟩
    filter_upwards [mq.coeFn_toLp, ae_μp_pos] with x hq hx
    simp only [r, q, if_neg h, hq, prim_congr ma.coeFn_toLp, prim_of_nonneg _ hx.le]
    exact prim_cast (V1_deriv hl) ca x
  let U : Layer P := ⟨wi l 0, g, w, q, r, ew, er, by intro h; simp [r,h]⟩
  refine ⟨U, ?_⟩
  have en : ‖g‖^2 + l*‖w‖^2 + l^2*‖q‖^2 = 2*wi l 0 - Hd l := by
    have i := sq_intA (L2.memLp g)
    have j := (sq_intA (L2.memLp w)).const_mul l
    have k := (sq_intA (L2.memLp q)).const_mul (l^2)
    erw [← (inner_self hl B).2, L2.norm_sq, L2.norm_sq, L2.norm_sq, ← integral_const_mul,
      ← integral_const_mul, ← integral_add i j, ← integral_add (i.add j) k]
    apply integral_congr_ae
    filter_upwards [mg.coeFn_toLp, mw.coeFn_toLp, mq.coeFn_toLp] with x hg hw hq
    simp only [Pi.add_apply, g,w,q,hg,hw,hq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [cost, U, Complex.ofReal_re]
  linarith

end Layer

def H (P l : ℝ) : ℝ := -sInf (range (Layer.cost (P := P) l))

def root (P μ : ℝ) : ℝ := sSup {l : ℝ | 0 < l ∧ μ ≤ H P l}

theorem H_ge (hP : 0 ≤ P) (hl : 0 < l) (U : Layer P) :
    -Layer.cost l U ≤ H P l :=
  neg_le_neg (csInf_le ⟨-Hd l, forall_mem_range.2 (Layer.lower hP hl)⟩ (mem_range_self U))

theorem H_le (hl : 0 < l) {c : ℝ} (h : ∀ U : Layer P, -Layer.cost l U ≤ c) :
    H P l ≤ c := by
  obtain ⟨U, _⟩ := Layer.trial P hl
  exact neg_le.mp (le_csInf ⟨_, mem_range_self U⟩ (forall_mem_range.2 fun V => neg_le.mp (h V)))

theorem H_le_Hd (hP : 0 ≤ P) (hl : 0 < l) : H P l ≤ Hd l :=
  H_le hl fun U => neg_le.mp (Layer.lower hP hl U)

theorem H_zero (hl : 0 < l) : H 0 l = Hd l := by
  obtain ⟨U, e⟩ := Layer.trial 0 hl
  apply (H_le_Hd le_rfl hl).antisymm
  simpa using (show Hd l ≤ -Layer.cost l U by linarith).trans (H_ge le_rfl hl U)

end Stagnation
