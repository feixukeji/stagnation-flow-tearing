import Stagnation.Energy

/-! Integrated energy inequality for arbitrary continuous energy data.
The time averages are differentiable in H¹. Their estimates pass to the
original trajectory by joint continuity, without any spatial moments. -/
open Set MeasureTheory Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Comoving
variable {X : Submodule ℂ H1} [CompleteSpace X] {ν : ℝ}

theorem integrate_upper {g f : ℝ → ℝ} (c : Continuous g) (b : Continuous f)
    (h : ∀ t > 0, ∃ d ≤ f t, HasDerivAt g d t) {T : ℝ} (ht : 0 ≤ T) :
    g T - g 0 ≤ ∫ t in (0:ℝ)..T, f t := by
  let u := fun s => g s - ∫ t in (0:ℝ)..s, f t
  have d : ∀ s, HasDerivAt (fun s => ∫ t in (0:ℝ)..s, f t) (f s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (b.intervalIntegrable _ _)
      b.aestronglyMeasurable.stronglyMeasurableAtFilter b.continuousAt
  have a : AntitoneOn u (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (c.sub (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt)).continuousOn ?_ ?_
    · rw [interior_Ici]
      intro t ht
      obtain ⟨v,_,e⟩ := h t ht
      exact (e.fun_sub (d t)).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro t ht
    obtain ⟨v,k,e⟩ := h t ht
    exact (e.fun_sub (d t)).deriv.le.trans (sub_nonpos.mpr k)
  have e := a (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [u,intervalIntegral.integral_same,sub_zero] at e
  linarith

private theorem limiting {T : ℝ} (g r : ℝ → ℝ → ℝ)
    (c1 : Continuous (Function.uncurry g)) (c2 : Continuous (Function.uncurry r))
    (e : ∀ h > 0, g h T - g h 0 ≤ ∫ t in (0:ℝ)..T, r h t) :
    g 0 T - g 0 0 ≤ ∫ t in (0:ℝ)..T, r 0 t := by
  have l : Continuous (fun h => g h T - g h 0) :=
    (c1.comp ((continuous_id (X := ℝ)).prodMk (continuous_const (y := T)))).sub
      (c1.comp ((continuous_id (X := ℝ)).prodMk (continuous_const (y := (0:ℝ)))))
  have b : Continuous (fun h => ∫ t in (0:ℝ)..T, r h t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := r) c2 _ _
  exact le_of_tendsto_of_tendsto
    ((l.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    ((b.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with h hh using e h hh)

set_option maxHeartbeats 600000 in
theorem integrated {y f : ℝ → X} {a : ℝ → ℝ}
    (ca : Continuous a) (ha : ∀ t > 0, 0 ≤ a t ∧ ∃ b ≤ 0, HasDerivAt a b t)
    (hn : 0 ≤ ν) (cy : Continuous y) (cf : Continuous f)
    (d : ∀ s > 0, HasDerivAt (fun r => mass X (y r)) (mass X (f s) - ν • y s) s)
    {T : ℝ} (ht : 0 ≤ T) :
    en (a T) (y T) - en (a 0) (y 0) ≤
    ∫ t in (0:ℝ)..T, 2*(form (a t) (y t) (f t) - ν*en (a t) (y t)) := by
  let g := fun h t => en (a t) (avg y h t)
  let r := fun h t => 2*(form (a t) (avg y h t) (avg f h t) - ν*g h t)
  have c1 : Continuous (Function.uncurry g) :=
    en_cont (ca.comp continuous_snd) (avg_cont cy)
  have c2 : Continuous (Function.uncurry r) := continuous_const.mul
    ((form_cont (ca.comp continuous_snd) (avg_cont cy) (avg_cont cf)).sub
      (continuous_const.mul c1))
  have e : ∀ h > 0, g h T - g h 0 ≤ ∫ t in (0:ℝ)..T, r h t := by
    intro h hh
    have u : Continuous (g h) := en_cont ca (avg_slice cy h)
    have v : Continuous (r h) := continuous_const.mul ((form_cont ca (avg_slice cy h) (avg_slice cf h)).sub (continuous_const.mul u))
    refine integrate_upper u v (fun t hx => ?_) ht
    obtain ⟨p,b,hb,db⟩ := ha t hx
    have e := dissipate hn p (average_mass (mass X) cy cf d hh hx.le)
    rw [form_sub] at e
    refine ⟨_,?_,en_deriv (avg_deriv cy hh t) db⟩
    unfold r g
    linarith [mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg ‖val X (avg y h t)‖)]
  have z := limiting g r c1 c2 e
  simp only [g,r,avg_zero] at z
  exact z

theorem c_decreasing (S k : ℝ) (t : ℝ) (ht : 0 < t) :
    0 ≤ c S k t ∧ ∃ b ≤ 0, HasDerivAt (c S k) b t := by
  refine ⟨sq_nonneg _,?_⟩
  have dt : HasDerivAt time (1/(1+2*t)) t := by
    have u : 0 < 1+2*t := by positivity
    have d := (((((hasDerivAt_id' t).const_mul 2).const_add 1).log u.ne').div_const 2)
    refine (d.congr_of_eventuallyEq ?_).congr_deriv (by field_simp)
    filter_upwards [lt_mem_nhds ht] with v hv
    simp [time,max_eq_left (le_of_lt hv)]
  have dr : HasDerivAt r (-(r t/(1+2*t))) t := by
    refine dt.fun_neg.exp.congr_deriv ?_
    unfold r; ring
  refine ⟨-4 * c S k t / (1+2*t), ?_,?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (by positivity)
  refine (((dr.pow 2).const_mul (δ S*k)).pow 2).congr_deriv ?_
  unfold c
  simp only [Pi.pow_apply]
  field_simp; ring

end Stagnation.Comoving
