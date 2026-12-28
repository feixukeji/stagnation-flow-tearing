import Stagnation.Plancherel
import Tearing.NB16

/-! Differentiation in the longitudinal direction for H¹ inputs.
The Schwartz test argument is adapted from Tearing/NB16.lean (Apache 2.0). -/
open MeasureTheory Set Filter Topology Tearing FourierTransform
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open Stagnation.Wave
noncomputable section
namespace Stagnation.Slices

theorem fourier_derivative (f : H1R) :
    (F2 (H1R.d f) : ℝ → ℂ) =ᵐ[volume] fun ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I *
      F2 (H1R.toL f) ξ := by
  have loc : LocallyIntegrable (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * F2 (H1R.toL f) ξ) := by
    exact LocallyIntegrable.continuous_mul (by fun_prop : Continuous fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ((Lp.memLp (F2 (H1R.toL f))).locallyIntegrable (by norm_num))
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) loc fun g hg hg1 => ?_
  set φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap (f := fun x => (g x : ℂ)) (hg1.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hg) with hφ
  have hφa : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  set u : 𝓢(ℝ, ℂ) := 𝓕⁻ φ with hu
  set u1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u with hu1
  set u2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u1 with hu2
  have du : ∀ x, HasDerivAt u (u1 x) x := fun x => u.differentiableAt.hasDerivAt
  have du1 : ∀ x, HasDerivAt u1 (u2 x) x := fun x => u1.differentiableAt.hasDerivAt
  have Fu : (𝓕 (u : ℝ → ℂ) : ℝ → ℂ) = φ := by
    have : 𝓕 u = φ := fourier_fourierInv_eq φ
    rw [← this]; exact (SchwartzMap.fourier_coe u).symm
  have Fu1 : ∀ ξ, (𝓕 (u1 : ℝ → ℂ) : ℝ → ℂ) ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * φ ξ := fun ξ => by
    rw [(fou_two (κ := 1) (u.integrable (μ := volume)) (u1.integrable (μ := volume)) (u2.integrable (μ := volume)) du du1 ξ).2, Fu]
  have e2 : F2 (u.toLp 2) = (φ.toLp 2 : LR) := by rw [F2_schwartz, hu, fourier_fourierInv_eq]
  have e3 : F2 (u1.toLp 2) = ((𝓕 u1).toLp 2 : LR) := F2_schwartz u1
  -- left side
  have l1 : ∫ x, g x • (F2 (H1R.d f) : ℝ → ℂ) x = inner ℂ (u.toLp 2 : LR) (H1R.d f) := by
    rw [← F2.inner_map_map, e2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp two_ne_zero] with x hx
    rw [hx, hφa, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
  have l2 : ∫ x, g x • (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * F2 (H1R.toL f) x) = -inner ℂ (u1.toLp 2 : LR) (H1R.toL f) := by
    rw [← F2.inner_map_map, e3, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 u1).coeFn_toLp two_ne_zero] with x hx
    rw [hx, SchwartzMap.fourier_coe, Fu1, hφa, RCLike.inner_apply, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.real_smul]; ring
  rw [l1, l2]
  have h : WithLp.toLp 2 (u.toLp 2 volume,u1.toLp 2 volume) ∈ H1Rsub := by
    refine ⟨u 0,?_⟩
    filter_upwards [u.coeFn_toLp two_ne_zero] with x hx
    change u.toLp 2 volume x = u 0 + ∫ t in (0:ℝ)..x, u1.toLp 2 volume t
    have a : (∫ t in (0:ℝ)..x, u1.toLp 2 volume t) = ∫ t in (0:ℝ)..x, u1 t :=
      intervalIntegral.integral_congr_ae ((u1.coeFn_toLp two_ne_zero volume).mono fun s h _ => h)
    rw [hx,a,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => du s)
      (u1.continuous.intervalIntegrable 0 x)]
    abel
  let v : H1R := ⟨_,h⟩
  exact eq_neg_of_add_eq_zero_right (H1R.ibp_inner f v)

theorem fourier_scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] ℂ) (u : L E) :
    A.compLpL 2 volume (𝓕 u) = F2 (A.compLpL 2 volume u) := by
  let B := A.compLpL 2 (volume : Measure ℝ)
  let L := Lp.fourierTransformₗᵢ ℝ E
  have c : IsClosed {u | B (L u) = F2 (B u)} :=
    isClosed_eq (B.continuous.comp L.continuous) (F2.continuous.comp B.continuous)
  have d : DenseRange (SchwartzMap.toLpCLM ℝ E 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  refine d.induction_on (p := fun f => B (L f) = F2 (B f)) u c ?_
  intro φ
  let ψ := SchwartzMap.postcompCLM A φ
  have e : B (φ.toLp 2 volume) = ψ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL (φ.toLp 2 volume),φ.coeFn_toLp two_ne_zero,
      ψ.coeFn_toLp two_ne_zero] with x a b d
    exact a.trans ((congrArg A b).trans d.symm)
  change B (𝓕 (φ.toLp 2 volume)) = F2 (B (φ.toLp 2 volume))
  rw [e,SchwartzMap.toLp_fourier_eq,F2_schwartz]
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL ((𝓕 φ).toLp 2 volume), (𝓕 φ).coeFn_toLp two_ne_zero,
    (𝓕 ψ).coeFn_toLp two_ne_zero] with x a b r
  refine a.trans ((congrArg A b).trans (Eq.trans ?_ r.symm))
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq',Real.fourier_eq',
    ← A.integral_comp_comm (integral_phase φ x)]
  exact integral_congr_ae (Eventually.of_forall fun _ => map_smul _ _ _)

theorem mode_relation {u : Transformed} {A B : CField →L[ℂ] ℂ}
    (h : Line.weak (B.compLpL 2 volume u) (A.compLpL 2 volume u)) :
    ∀ᵐ k ∂(volume : Measure ℝ), A ((𝓕 u) k) =
      ((2*Real.pi*k:ℝ):ℂ)*Complex.I * B ((𝓕 u) k) := by
  obtain ⟨v,ev,ed⟩ := Line.to_H1R h
  have a := fourier_derivative v
  rw [ev,ed,← fourier_scalar,← fourier_scalar] at a
  filter_upwards [a,A.coeFn_compLpL (𝓕 u),B.coeFn_compLpL (𝓕 u)] with k e b c
  rw [← b,← c]; exact e
end Stagnation.Slices
