import Stagnation.Slices

/-! Slicing is a surjective isometry. The inverse is constructed by
density of simple functions with values in the transverse Hilbert space. -/
open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Stagnation.Slices
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace.SeparableSpace E]

theorem curry_unique {f : Flat E} {g : L (L E)} (h : Represents f g) :
    curryL f = g := by
  apply Lp.ext
  filter_upwards [curry_ae f,h] with y a b
  apply Lp.ext
  filter_upwards [a,b] with x i j using i.trans j.symm

theorem curry_add (f g : Flat E) : curryL (f+g) = curryL f + curryL g := by
  apply curry_unique
  filter_upwards [curry_ae f,curry_ae g,Lp.coeFn_add (curryL f) (curryL g),
    product_ae (Lp.coeFn_add f g)] with y a b c d
  rw [c,Pi.add_apply]
  filter_upwards [a,b,d,Lp.coeFn_add (curryL f y) (curryL g y)] with x i j k l
  rw [k,l,Pi.add_apply,Pi.add_apply,i,j]

theorem curry_smul (r : ℝ) (f : Flat E) : curryL (r • f) = r • curryL f := by
  apply curry_unique
  filter_upwards [curry_ae f,Lp.coeFn_smul r (curryL f),
    product_ae (Lp.coeFn_smul r f)] with y a c d
  rw [c,Pi.smul_apply]
  filter_upwards [a,d,Lp.coeFn_smul r (curryL f y)] with x i k l
  rw [k,l,Pi.smul_apply,Pi.smul_apply,i]

def curryIsometry (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] : Flat E →ₗᵢ[ℝ] L (L E) where
  toFun := curryL
  map_add' := curry_add
  map_smul' := curry_smul
  norm_map' := curry_norm

theorem indicator_preimage (c : L E) {s : Set ℝ} (hs : MeasurableSet s)
    (h : volume s < ⊤) :
    ∃ f : Flat E, curryL f = indicatorConstLp 2 hs h.ne c := by
  let u : Plane → E := fun z => s.indicator (fun _ => c z.1) z.2
  have a : StronglyMeasurable u := by
    have m := ((Lp.stronglyMeasurable c).comp_measurable
      (measurable_fst : Measurable (Prod.fst : Plane → ℝ))).indicator (measurable_snd hs)
    rw [show u = (Prod.snd ⁻¹' s).indicator (c ∘ Prod.fst : Plane → E) from ?_]; exact m
    funext z
    by_cases e : z.2 ∈ s <;> simp [u,e]
  have i : MemLp u 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable]
    have m : AEStronglyMeasurable (fun z => ‖u z‖^2) (volume.prod volume) :=
      (a.norm.pow 2).aestronglyMeasurable
    apply (integrable_prod_iff' m).mpr
    constructor
    · refine Eventually.of_forall fun y => ?_
      by_cases e : y ∈ s
      · simpa [u,e] using (Lp.memLp c).norm.integrable_sq
      simp [u,e]
    have k : Integrable (s.indicator fun _ => ‖c‖^2) volume :=
      (integrable_indicator_iff hs).mpr (integrableOn_const h.ne)
    refine k.congr (Eventually.of_forall fun y => ?_)
    by_cases e : y ∈ s
    · simp only [u,indicator_of_mem e,Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sq c
    simp [u,e]
  refine ⟨i.toLp _,curry_unique ?_⟩
  have k : (indicatorConstLp 2 hs (μ := volume) h.ne c : ℝ → L E) =ᵐ[volume]
      s.indicator (fun _ => c) := indicatorConstLp_coeFn
  filter_upwards [k,product_ae i.coeFn_toLp] with y a b
  rw [a]
  by_cases e : y ∈ s
  · rw [indicator_of_mem e]
    filter_upwards [b] with x hx
    simp [hx,u,e]
  rw [indicator_of_notMem e]
  filter_upwards [b,Lp.coeFn_zero E 2 (volume : Measure ℝ)] with x hx hz
  simp [hx,hz,u,e]

theorem onto (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] : Function.Surjective (curryIsometry E) := by
  intro g
  apply Lp.induction (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (fun g => ∃ f : Flat E, curryIsometry E f = g) _ _ _ g
  · intro c s hs h
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact indicator_preimage c hs h
  · rintro _ _ hf hg _ ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,hu,hv]⟩
  exact (curryIsometry E).isometry.isClosedEmbedding.isClosed_range

def fubini (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] : Flat E ≃ₗᵢ[ℝ] L (L E) :=
  LinearIsometryEquiv.ofSurjective (curryIsometry E) (onto E)

end Stagnation.Slices
