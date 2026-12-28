import Stagnation.All.Coordinates

/-! Use the mean of |a|² instead of a finite sum of squared means.
This retains all shorter means by Cauchy–Schwarz. -/
open Set Filter Topology Tearing MeasureTheory
open Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.All
variable {l u b x : ℝ}

def box (l : ℝ) := (Ioc 0 l).indicator (fun _ : ℝ => (1:ℝ))

theorem box_bdd (l : ℝ) : BddM (box l) := by
  refine ⟨aestronglyMeasurable_const.indicator measurableSet_Ioc,1,fun x _ => ?_⟩
  by_cases h : x ∈ Ioc 0 l <;> simp [box,h]

def cut (l : ℝ) := mulL (box l)

theorem cut_sym (l : ℝ) (v w : L2) :
    ⟪cut l v,w⟫_ℂ = ⟪v,cut l w⟫_ℂ := mulL_symm (box_bdd l) _ _

theorem cut_ae (l : ℝ) (u : L2) :
    ∀ᵐ x ∂μp, cut l u x = (Ioc 0 l).indicator (u : ℝ → ℂ) x := by
  filter_upwards [mulL_ae (box_bdd l) u] with x a
  rw [cut,a]
  by_cases h : x ∈ Ioc 0 l <;> simp [box,h]

theorem cut_cut (l : ℝ) (v : L2) : cut l (cut l v) = cut l v := by
  apply Lp.ext
  filter_upwards [cut_ae l (cut l v),cut_ae l v] with x e f
  rw [e]
  by_cases h : x ∈ Ioc 0 l
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,f,indicator_of_notMem h]

theorem cut_sq (l : ℝ) (v : L2) {f : ℝ → ℂ} (e : ∀ᵐ x ∂μp, v x = f x) :
    ‖cut l v‖^2 = ∫ x in Ioc 0 l, ‖f x‖^2 := by
  rw [L2.norm_sq,← inter_eq_self_of_subset_right (show Ioc 0 l ⊆ Ioi (0:ℝ) from Ioc_sub),
    ← setIntegral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [e,cut_ae l v] with x b a
  rw [a]
  by_cases h : x ∈ Ioc 0 l
  · rw [indicator_of_mem h,indicator_of_mem h,b]
  rw [indicator_of_notMem h,indicator_of_notMem h,norm_zero]; norm_num

theorem cut_uniform {v : L2} (e : 0 ≤ l) {M : ℝ}
    (a : ∀ᵐ x ∂μp, x ≤ l → ‖v x‖^2 ≤ M) :
    ‖cut l v‖^2 ≤ l*M := by
  rw [cut_sq l v (f := fun x => v x) (Eventually.of_forall fun _ => rfl)]
  have b : (∫ x in Ioc (0:ℝ) l, M) = l*M := by
    rw [← intervalIntegral.integral_of_le e,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [← b]
  refine integral_mono_ae ((L2.memLp v).norm.integrable_sq.mono_measure
    (Measure.restrict_mono Ioc_sub le_rfl)) (integrableOn_const (by simp)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_sub a,
    ae_restrict_mem measurableSet_Ioc] with x h hx using h hx.2

theorem cut_le (l : ℝ) (v : L2) : ‖cut l v‖^2 ≤ ‖v‖^2 := by
  rw [cut_sq l v (f := fun x => v x) (Eventually.of_forall fun _ => rfl),L2.norm_sq]
  exact setIntegral_mono_set (L2.memLp v).norm.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _) (sub_ae Ioc_sub)

theorem cut_sample (a : H1) (hx : 0 ≤ x) (h : x < u) (e : u ≤ l) :
    ∃ z ∈ Icc x u, (u-x)*‖H1.f a z‖^2 ≤ ‖cut l (H1.toL2 a)‖^2 := by
  have c := (H1.f_continuous a).norm.pow 2
  obtain ⟨z,hz,m⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr h.le) c.continuousOn
  refine ⟨z,hz,?_⟩
  have t := intervalIntegral.integral_mono_on h.le (intervalIntegrable_const
    (c := ‖H1.f a z‖^2)) (c.intervalIntegrable x u (μ := volume)) (fun _ h => m h)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le h.le] at t
  rw [cut_sq _ _ (H1.ae_eq a)]
  exact t.trans (setIntegral_mono_set (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun _ => sq_nonneg _) (sub_ae (Ioc_subset_Ioc hx e)))

def penalty (b l : ℝ) (a : H1) := ‖cut l (H1.toL2 a)‖^2 / (b*l)

theorem penalty_nn (hb : 0 < b) (hl : 0 < l) (a : H1) :
    0 ≤ penalty b l a := by unfold penalty; positivity

theorem penalty_eq (hb : 0 < b) (hl : 0 < l) (a : H1) :
    ‖cut l (H1.toL2 a)‖^2 = b*l*penalty b l a :=
  (mul_div_cancel₀ _ (mul_pos hb hl).ne').symm

theorem cut_field (hl : 0 < l) (s : ℝ) (g : H10) :
    ‖cut l (field s (val H10 g))‖ ≤ β*l^2*‖dx H10 g‖ := by
  have bp := β_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [show (β*l^2*‖dx H10 g‖)^2 = l*(β*l*(√l*‖H1.d g‖))^2 by
    rw [mul_pow (β*l),mul_pow (√l),Real.sq_sqrt hl.le]
    change (β*l^2*‖H1.d g‖)^2 = _
    ring]
  apply cut_uniform hl.le
  filter_upwards [field_value s (val H10 g),H1.ae_eq g,ae_μp_pos] with x i j hx
  intro h
  change val H10 g x = H1.f g x at j
  rw [i,j,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have k := H1.f_sub_zero_le g hx.le
  rw [mem_H10.mp g.2,sub_zero] at k
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul ((field_near s hx).trans (mul_le_mul_of_nonneg_left h bp.le))
    (k.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (norm_nonneg _)))
      (norm_nonneg _) (by positivity)

end Stagnation.All
