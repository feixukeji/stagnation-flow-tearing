import MathlibImports
import Stagnation.Fubini

/-! Conjugation symmetry of the vector-valued Fourier transform on L².
The normal variable stays in a Hilbert space throughout. -/
open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal InnerProductSpace ComplexConjugate SchwartzMap
noncomputable section
namespace Stagnation.Slices
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def flip (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : L E →ₗᵢ[ℂ] L E :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => -x) (Measure.measurePreserving_neg volume)
theorem flip_ae (f : L E) :
    ∀ᵐ x ∂(volume : Measure ℝ), flip E f x = f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

theorem flip_flip (f : L E) : flip E (flip E f) = f := by
  apply Lp.ext
  filter_upwards [flip_ae (flip E f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (flip_ae f)] with x a b
  rw [a,b,neg_neg]

theorem integral_phase (φ : 𝓢(ℝ,E)) (y : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (↑(-2*Real.pi*⟪x,y⟫_ℝ)*Complex.I) • φ x) := by
  refine φ.integrable.mono ?_ ?_
  · have c := φ.continuous
    exact (show Continuous (fun x : ℝ =>
      Complex.exp (↑(-2*Real.pi*⟪x,y⟫_ℝ)*Complex.I) • φ x) by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem fourier_conjugate (J : E →L[ℝ] E)
    (anti : ∀ z : ℂ, ∀ x, J (z • x) = conj z • J x) (f : L E) :
    J.compLpL 2 volume (𝓕 f) = flip E (𝓕 (J.compLpL 2 volume f)) := by
  let A := J.compLpL 2 (volume : Measure ℝ)
  let F := Lp.fourierTransformₗᵢ ℝ E
  have c : IsClosed {u | A (F u) = flip E (F (A u))} :=
    isClosed_eq (A.continuous.comp F.continuous)
      ((flip E).continuous.comp (F.continuous.comp A.continuous))
  have dense : DenseRange (SchwartzMap.toLpCLM ℝ E 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  refine dense.induction_on (p := fun u => A (F u) = flip E (F (A u))) f c ?_
  intro φ
  let ψ := SchwartzMap.postcompCLM J φ
  have e : A (φ.toLp 2 volume) = ψ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [J.coeFn_compLpL (φ.toLp 2 volume),φ.coeFn_toLp two_ne_zero,
      ψ.coeFn_toLp two_ne_zero] with x a b d
    exact a.trans ((congrArg J b).trans d.symm)
  change A (𝓕 (φ.toLp 2 volume)) = flip E (𝓕 (A (φ.toLp 2 volume)))
  rw [e,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [J.coeFn_compLpL ((𝓕 φ).toLp 2 volume), (𝓕 φ).coeFn_toLp two_ne_zero,
    flip_ae ((𝓕 ψ).toLp 2 volume),(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (p := fun x => (𝓕 ψ).toLp 2 volume x = 𝓕 ψ x) ((𝓕 ψ).coeFn_toLp two_ne_zero volume)] with x a b r d
  refine a.trans ((congrArg J b).trans (Eq.trans ?_ (r.trans d).symm))
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq',Real.fourier_eq',
    ← J.integral_comp_comm (integral_phase φ x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only [ψ,SchwartzMap.postcompCLM_apply]
  rw [anti,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,inner_neg_right]
  push_cast; ring_nf

theorem real_iff_symmetric (J : E →L[ℝ] E)
    (anti : ∀ z : ℂ, ∀ x, J (z • x) = conj z • J x) (f : L E) :
    J.compLpL 2 volume f = f ↔ J.compLpL 2 volume (𝓕 f) = flip E (𝓕 f) := by
  rw [fourier_conjugate J anti]
  exact ⟨fun h => by rw [h],fun h => (Lp.fourierTransformₗᵢ ℝ E).injective
    ((flip E).injective h)⟩

end Stagnation.Slices
