import MathlibImports
import Stagnation.Equations
/-! The L² Fubini isometry, slicing the physical plane at fixed longitudinal
coordinate. All statements of representation are a.e. in both coordinates. -/
open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Stagnation.Slices

local instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem measurable_dist {X E : Type*} [MeasurableSpace X] [MetricSpace E]
    [SecondCountableTopology E] {f : X → E}
    (h : ∀ w, Measurable (fun x => dist (f x) w)) : StronglyMeasurable f := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  let J := {p : E × ℝ // Metric.ball p.1 p.2 ⊆ s}
  let u := fun j : J => Metric.ball j.val.1 j.val.2
  have e : s = ⋃ j : J, u j := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r,p,b⟩ := Metric.isOpen_iff.mp hs _ hx
      exact mem_iUnion.mpr ⟨⟨(x,r),b⟩,Metric.mem_ball_self p⟩
    exact iUnion_subset fun j => j.property
  obtain ⟨T,c,d⟩ := TopologicalSpace.isOpen_iUnion_countable u (fun _ => Metric.isOpen_ball)
  rw [e,← d,preimage_iUnion₂]
  exact MeasurableSet.biUnion c fun j _ => measurableSet_lt (h j.val.1) measurable_const

abbrev L (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure ℝ)
abbrev Flat (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure Plane)

theorem norm_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} (u : Lp E 2 μ) : ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℝ) u u
  simpa only [real_inner_self_eq_norm_sq] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace.SeparableSpace E]

theorem measurable_slices (f : Plane → E) (m : StronglyMeasurable f)
    (h : ∀ y : ℝ, MemLp (fun x => f (x,y)) 2 volume) :
    StronglyMeasurable (fun y => (h y).toLp _) := by
  apply measurable_dist
  intro w
  have i : StronglyMeasurable (Function.uncurry fun x y => ‖f (x,y)-w x‖^2) :=
    (m.sub ((Lp.stronglyMeasurable w).comp_measurable measurable_fst)).norm.pow 2
  have b := i.integral_prod_left (μ := volume)
  have e : (fun y => dist ((h y).toLp _) w) = fun y => √(∫ x, ‖f (x,y)-w x‖^2) := by
    funext y
    rw [dist_eq_norm]
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _),norm_sq]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((h y).toLp _) w,(h y).coeFn_toLp] with x a c
    rw [a,Pi.sub_apply,c]
  rw [e]
  exact Real.continuous_sqrt.measurable.comp b.measurable

def Represents (f : Plane → E) (g : ℝ → L E) : Prop :=
  ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ), g y x = f (x,y)

theorem product_ae {p : Plane → Prop} (h : ∀ᵐ z ∂(volume : Measure Plane), p z) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ), p (x,y) := by
  rw [Measure.volume_eq_prod] at h
  have e : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), p (Prod.swap z) := by
    have a : MeasurePreserving Prod.swap (volume : Measure Plane) volume := by
      rw [Measure.volume_eq_prod]; exact ⟨measurable_swap,Measure.prod_swap⟩
    exact a.quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod e

theorem slice_sq {f : Plane → E} {g : ℝ → L E} (h : Represents f g) :
    ∀ᵐ y ∂(volume : Measure ℝ), ‖g y‖^2 = ∫ x, ‖f (x,y)‖^2 := by
  filter_upwards [h] with y hy
  rw [norm_sq]
  exact integral_congr_ae (hy.mono fun _ e => by simp only [e])

theorem slice_exist (f : Flat E) : ∃ g : L (L E), Represents f g := by
  have m := Lp.stronglyMeasurable f
  have i : Integrable (fun z => ‖f z‖^2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := (Lp.memLp f).norm.integrable_sq
  have h := i.prod_left_ae
  rw [ae_iff] at h
  obtain ⟨N,sub,mN,z⟩ := exists_measurable_superset_of_null h
  let F := (Prod.snd ⁻¹' Nᶜ).indicator f
  have c : StronglyMeasurable F := m.indicator (measurable_snd mN.compl)
  have r : ∀ y, MemLp (fun x => F (x,y)) 2 volume := by
    intro y
    refine (memLp_two_iff_integrable_sq_norm
      (c.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr ?_
    by_cases hy : y ∈ N
    · simp [F,hy]
    have d : Integrable (fun x => ‖f (x,y)‖^2) := of_not_not fun k => hy (sub k)
    simpa [F,hy] using d
  let v := fun y => (r y).toLp _
  have a : Represents f v := by
    have ev : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ N := by simpa [ae_iff] using z
    filter_upwards [ev] with y hy
    filter_upwards [(r y).coeFn_toLp] with x e
    simpa [v,F,hy] using e
  have j : MemLp v 2 volume :=
    (memLp_two_iff_integrable_sq_norm (measurable_slices F c r).aestronglyMeasurable).mpr
      (i.integral_prod_right.congr ((slice_sq a).mono fun _ e => e.symm))
  refine ⟨j.toLp _,?_⟩
  filter_upwards [j.coeFn_toLp,a] with y e h
  rw [e]; exact h

def curryL (f : Flat E) : L (L E) := (slice_exist f).choose

theorem curry_ae (f : Flat E) : Represents f (curryL f) := (slice_exist f).choose_spec

theorem curry_norm (f : Flat E) : ‖curryL f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have i : Integrable (fun z => ‖f z‖^2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := (Lp.memLp f).norm.integrable_sq
  rw [norm_sq,norm_sq]
  exact (integral_congr_ae (slice_sq (curry_ae f))).trans (integral_prod_symm _ i).symm

end Stagnation.Slices
