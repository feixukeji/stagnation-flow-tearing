import Stagnation.Plane.SpectralTest

/-! Integrating the wave identities in frequency. Time slices may be
represented by different L² representatives. Joint measurability is
obtained from countably many time evaluations. -/
open Set Filter Topology MeasureTheory Tearing
open scoped InnerProductSpace ComplexConjugate
open Stagnation.Wave Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian

set_option maxHeartbeats 800000 in
theorem joint_ae {f : ℝ → ℝ → ℝ} {m : Measure ℝ} [IsFiniteMeasure m]
    (c : ∀ᵐ k ∂μp, Continuous (fun t => f t k))
    (a : ∀ t, AEStronglyMeasurable (f t) μp) :
    AEStronglyMeasurable (Function.uncurry f) (m.prod μp) := by
  have idm : StronglyMeasurable (id : ℝ → ℝ) := stronglyMeasurable_id
  let u := idm.approx
  let g := fun (n : ℕ) (p : Plane) => (a (u n p.1)).mk (f (u n p.1)) p.2
  have b (n : ℕ) : StronglyMeasurable (g n) := by
    let v := fun (t : (u n).range) => (a t.val).mk (f t.val)
    have j : StronglyMeasurable (Function.uncurry v) :=
      stronglyMeasurable_uncurry_of_countable fun t => (a t.val).stronglyMeasurable_mk
    let L := fun p : Plane => (⟨u n p.1,SimpleFunc.mem_range_self _ _⟩ : (u n).range)
    have i : Measurable L := ((u n).measurable.comp measurable_fst).subtype_mk
    have h : g n = Function.uncurry v ∘ fun x => (L x,x.2) := by funext x; rfl
    rw [h]
    exact j.comp_measurable (i.prodMk measurable_snd)
  have e : ∀ᵐ k ∂μp, ∀ n, ∀ t ∈ Set.range (u n), f t k = (a t).mk (f t) k := by
    apply ae_all_iff.mpr
    intro n
    exact (ae_ball_iff (u n).finite_range.countable).mpr fun t _ => (a t).ae_eq_mk
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (b n).aestronglyMeasurable) ?_
  have h : Measure.QuasiMeasurePreserving Prod.snd (m.prod μp) μp :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [Measure.QuasiMeasurePreserving.ae h c,
    Measure.QuasiMeasurePreserving.ae h e] with p cp ep
  refine ((cp.tendsto p.1).comp (idm.tendsto_approx p.1)).congr fun n => ?_
  exact ep n _ ⟨p.1,rfl⟩

variable {t T : ℝ}

theorem time_swap {f : ℝ → ℝ → ℝ} (ht : 0 ≤ t)
    (c : ∀ᵐ k ∂μp, ContinuousOn (fun u => f u k) (Ici 0))
    (i : ∀ u ≥ 0, Integrable (f u) μp)
    {B : ℝ} (b : ∀ u ∈ Icc 0 t, (∫ k, ‖f u k‖ ∂μp) ≤ B) :
    (∫ k, (∫ u in (0:ℝ)..t, f u k) ∂μp) =
      ∫ u in (0:ℝ)..t, ∫ k, f u k ∂μp := by
  let g := fun u k => f (max u 0) k
  let m := volume.restrict (Ioc 0 t)
  haveI : IsFiniteMeasure m := ⟨by simp [m]⟩
  have cg : ∀ᵐ k ∂μp, Continuous (fun s => g s k) := c.mono fun k h =>
    h.comp_continuous (continuous_id.max continuous_const) (fun s => mem_Ici.mpr (le_max_right _ _))
  have ig : ∀ u, Integrable (g u) μp := fun _ => i _ (le_max_right _ _)
  have a := joint_ae (m := m) cg (fun u => (ig u).aestronglyMeasurable)
  have e : Integrable (Function.uncurry g) (m.prod μp) := by
    apply (integrable_prod_iff a).mpr
    refine ⟨Eventually.of_forall ig, (integrable_const B).mono'
      a.norm.integral_prod_right' ?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    change ‖∫ k, ‖f (max u 0) k‖ ∂μp‖ ≤ B
    rw [max_eq_left hu.1.le,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact b u (Ioc_subset_Icc_self hu)
  simp_rw [intervalIntegral.integral_of_le ht]
  calc
    _ = ∫ k, (∫ u, g u k ∂m) ∂μp := by
      apply integral_congr_ae
      refine Eventually.of_forall fun k => ?_
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      simp [g,max_eq_left hu.1.le]
    _ = ∫ u, (∫ k, g u k ∂μp) ∂m := integral_integral_swap e.swap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      simp [g,max_eq_left hu.1.le]

theorem plane_deriv {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ}
    (d : ∀ᵐ k ∂μp, ContinuousOn (fun u => g u k) (Ici 0) ∧ ∀ t ≥ 0,
      HasDerivWithinAt (fun u => f u k) (g t k) (Ici 0) t)
    (i : ∀ t ≥ 0, Integrable (f t) μp)
    (j : ∀ t ≥ 0, Integrable (g t) μp)
    (b : ∀ t ≥ 0, ∃ B, ∀ u ∈ Icc 0 t, (∫ k, ‖g u k‖ ∂μp) ≤ B)
    (a : ∀ t ≥ 0, F t = ∫ k, f t k ∂μp) (z : ∀ t ≥ 0, G t = ∫ k, g t k ∂μp)
    (cg : ContinuousOn G (Ici 0)) (ht : 0 ≤ t) :
    HasDerivWithinAt F (G t) (Ici 0) t := by
  have e : ∀ r ≥ 0, F r = F 0 + ∫ u in (0:ℝ)..r, G u := by
    intro r hr
    obtain ⟨B,hB⟩ := b r hr
    rw [← sub_eq_iff_eq_add',a _ hr,a _ le_rfl,← integral_sub (i r hr) (i _ le_rfl)]
    have w : (∫ u in (0:ℝ)..r, G u) = ∫ u in (0:ℝ)..r, ∫ k, g u k ∂μp := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hr] at hu
      exact z _ hu.1
    rw [w,← time_swap hr (d.mono fun _ h => h.1) j hB]
    apply integral_congr_ae
    filter_upwards [d] with k h
    have cf : ContinuousOn (fun u => f u k) (Ici 0) := fun u hu => (h.2 u hu).continuousWithinAt
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
      (cf.mono Icc_subset_Ici_self)
      (fun s hs => (h.2 _ hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hr]; exact h.1.mono Icc_subset_Ici_self))
  let G' := fun u => G (max u 0)
  have c : Continuous G' := cg.comp_continuous (continuous_id.max continuous_const)
    fun _ => mem_Ici.mpr (le_max_right _ _)
  have q : ∀ u ≥ 0, F u = F 0 + ∫ s in (0:ℝ)..u, G' s := by
    intro u h
    rw [e u h]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le h] at hs
    simp [G',hs.1]
  have l := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  rw [show G' t = G t by simp [G',ht]] at l
  exact (l.const_add (F 0)).hasDerivWithinAt.congr (fun u h => q u h) (q t ht)

end Stagnation.Cartesian
