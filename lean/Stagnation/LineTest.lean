import MathlibImports
import Tearing.WL1

/-! A locally integrable function on the line with distributional
derivative zero is constant. We only need real scalar tests. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ContDiff
noncomputable section
namespace Stagnation.Line

theorem bounded_support {E : Type*} [Zero E] {f : ℝ → E} (h : HasCompactSupport f) :
    ∃ R > 0, ∀ x, R ≤ |x| → f x = 0 := by
  obtain ⟨r,b⟩ := h.isCompact.isBounded.subset_ball 0
  refine ⟨max r 1,lt_max_of_lt_right one_pos,fun x hx => image_eq_zero_of_notMem_tsupport ?_⟩
  intro e
  have g := Metric.mem_ball.mp (b e)
  rw [Real.dist_eq,sub_zero] at g
  exact g.not_ge ((le_max_left _ _).trans hx)

theorem primitive_test {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (he : ∫ x, f x = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ deriv g = f := by
  obtain ⟨R,hR,b⟩ := bounded_support hs
  let g := fun x => ∫ t in (-R)..x, f t
  have h : ∀ x, HasDerivAt g (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have e : deriv g = f := funext fun x => (h x).deriv
  refine ⟨g,contDiff_infty_iff_deriv.mpr ⟨fun x => (h x).differentiableAt,e.symm ▸ hf⟩,?_,e⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
  intro x hx
  by_contra hn
  apply hx
  unfold g
  rcases lt_or_ge x (-R) with a|a
  · rw [intervalIntegral.integral_symm]
    have z : (∫ t in x..-R, f t) = ∫ _ in x..-R, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le a.le] at ht
      exact b t (by linarith [ht.2,neg_le_abs t])
    rw [z,intervalIntegral.integral_zero,neg_zero]
  have c : R < x := lt_of_not_ge fun h => hn ⟨a,h⟩
  rw [intervalIntegral.integral_of_le a]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans he
  intro y hy
  apply b
  by_contra! hr
  exact hy ⟨(abs_lt.mp hr).1,((abs_lt.mp hr).2.trans c).le⟩

theorem weak_constant {u : ℝ → ℂ} (hu : LocallyIntegrable u volume)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, deriv g x • u x) = 0) :
    ∃ c : ℂ, ∀ᵐ x ∂(volume : Measure ℝ), u x = c := by
  have k : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∫ x, f x) = 0 →
      (∫ x, f x • u x) = 0 := by
    intro f a b i
    obtain ⟨g,c,d,e⟩ := primitive_test a b i
    rw [← e]; exact h _ c d
  by_cases e : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∫ x, f x) ≠ 0
  · obtain ⟨f,hf,sf,i⟩ := e
    let m := ∫ x, f x
    let v := ∫ x, f x • u x
    refine ⟨m⁻¹ • v, ae_eq_of_integral_contDiff_smul_eq hu
      (continuous_const.locallyIntegrable (f := fun _ : ℝ => m⁻¹ • v)) ?_⟩
    intro g hg sg
    let r := (∫ x, g x)/m
    have cr : ContDiff ℝ ∞ (fun x => r * f x) := contDiff_const.mul hf
    have sr : HasCompactSupport (fun x => r * f x) :=
      HasCompactSupport.mul_left (f := fun _ => r) sf
    have j : (∫ x, (g x - r * f x)) = 0 := by
      rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport sg)
        (cr.continuous.integrable_of_hasCompactSupport sr),integral_const_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ i).symm
    have a := k (fun x => g x - r * f x) (hg.sub cr) (sg.sub sr) j
    simp only [sub_smul,mul_smul] at a
    have gi := hu.integrable_smul_left_of_hasCompactSupport hg.continuous sg
    have fi := hu.integrable_smul_left_of_hasCompactSupport hf.continuous sf
    rw [integral_sub gi (show Integrable (fun x => r • f x • u x) volume from fi.smul r),
      integral_smul] at a
    rw [integral_smul_const,smul_smul,← div_eq_mul_inv]
    exact sub_eq_zero.mp a
  refine ⟨0,ae_eq_zero_of_integral_contDiff_smul_eq_zero hu fun g a b => k g a b ?_⟩
  exact of_not_not fun n => e ⟨g,a,b,n⟩

end Stagnation.Line
