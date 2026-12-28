import Stagnation.Potential

/-! Multiplication in the transported coordinate. Only the field and its
first derivative are needed if the force is written in divergence form. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation.Comoving

def scaled (f : ℝ → ℝ) (t x : ℝ) := f (Real.exp (-t)*x)

theorem scaled_bdd {f : ℝ → ℝ} (hf : BddM f) (cf : Continuous f) (t : ℝ) :
    BddM (scaled f t) := by
  obtain ⟨M,hM⟩ := hf.bdd
  exact BddM.of_continuous (cf.comp (continuous_const.mul continuous_id))
    ⟨M,fun _ h => hM _ (mul_pos (Real.exp_pos _) h)⟩

theorem scaled_diff {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    {C : ℝ} (b : ∀ x > 0, x*|g x| ≤ C) {x : ℝ} (hx : 0 < x)
    (s t : ℝ) : |scaled f s x - scaled f t x| ≤ C*|s-t| := by
  let u := fun s => scaled f s x
  have du : ∀ r, HasDerivAt u (-(Real.exp (-r)*x)*g (Real.exp (-r)*x)) r := by
    intro r
    refine ((d _).comp r (((hasDerivAt_id' r).fun_neg.exp).mul_const x)).congr_deriv ?_
    ring
  have m : ∀ a b : ℝ, a < b → |u b - u a| ≤ C*|b-a| := by
    intro a b' h
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope u h
      (fun r _ => (du r).continuousAt.continuousWithinAt)
      (fun r _ => (du r).differentiableAt.differentiableWithinAt)
    have p : 0 < Real.exp (-z)*x := by positivity
    have q := b _ p
    rw [← div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h.ne')),← abs_div,← e,(du z).deriv,
      abs_mul,abs_neg,abs_of_pos p]
    exact q
  rcases lt_trichotomy s t with h|rfl|h
  · rw [abs_sub_comm,abs_sub_comm s t]; exact m s t h
  · simp
  exact m t s h

theorem scaled_cont {f g : ℝ → ℝ} (hf : BddM f) (cf : Continuous f)
    (d : ∀ x, HasDerivAt f (g x) x) {C : ℝ} (hC : 0 ≤ C) (b : ∀ x > 0, x*|g x| ≤ C) :
    Continuous (fun t => mulL (scaled f t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have c : Tendsto (fun s => C*|s-t|) (𝓝 t) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 t)).sub_const t).abs.const_mul C)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) c
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  apply L2.norm_le_of_ae (by positivity)
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (mulL (scaled f s) z) (mulL (scaled f t) z),
    mulL_ae (scaled_bdd hf cf s) z,mulL_ae (scaled_bdd hf cf t) z,ae_μp_pos] with x a h k hx
  rw [a,Pi.sub_apply,h,k,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (scaled_diff d b hx s t) (norm_nonneg _)

theorem G_le_four {x : ℝ} (hx : 0 < x) : |G x| ≤ 4 := by
  apply le_trans _ (G_bound hx.le)
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)

theorem bddG : BddM G := BddM.of_continuous G_cont ⟨4,fun _ h => G_le_four h⟩
theorem bddG' : BddM (deriv G) := by
  refine BddM.of_continuous dG_cont ⟨10, fun x h => le_trans ?_ (dG_bound h.le)⟩
  exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith)

theorem field_cont : Continuous (fun t => mulL (scaled G t)) := by
  apply scaled_cont (g := deriv G) bddG G_cont (fun x => by rw [dG_eq]; exact G_deriv x)
    (show (0:ℝ) ≤ 40 by norm_num)
  intro x hx
  linarith [dG_weight hx.le,G_le_four hx,le_abs_self (G x)]

theorem slope_cont : Continuous (fun t => mulL (scaled (deriv G) t)) := by
  apply scaled_cont (g := deriv (deriv G)) bddG' dG_cont
    (fun x => by rw [ddG_eq]; exact G_second x) (show (0:ℝ) ≤ 22 by norm_num)
  intro x hx
  linarith [mul_le_mul_of_nonneg_left (ddG_le hx) hx.le,G_tail hx]

end Stagnation.Comoving
