import Stagnation.PlaneTest
/-! Separated tests and longitudinal rescaling. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Stagnation.Slices

def tensor (a b : ℝ) (φ ψ : ℝ → ℝ) (z : Plane) :=
  φ (a⁻¹ * z.1) * ψ (b⁻¹ * z.2)

variable {a b : ℝ} {φ ψ : ℝ → ℝ}

theorem scale_test (ha : 0 < a) (p : ScalarTest φ) :
    HasCompactSupport (fun x => φ (a⁻¹*x)) := by
  obtain ⟨R,hR,h⟩ := Line.bounded_support p.2
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(a*R)) (b := a*R))
  intro x hx
  apply abs_le.mp
  by_contra! t
  apply hx
  apply h
  rw [abs_mul, abs_of_pos (inv_pos.mpr ha), le_inv_mul_iff₀ ha]
  exact t.le

theorem tensor_smooth (ha : 0 < a) (hb : 0 < b) (p : ScalarTest φ) (q : ScalarTest ψ) :
    Smooth (tensor a b φ ψ) := by
  constructor
  · exact (p.1.comp (contDiff_const.mul contDiff_fst)).mul (q.1.comp (contDiff_const.mul contDiff_snd))
  refine HasCompactSupport.of_support_subset_isCompact
    ((scale_test ha p).isCompact.prod (scale_test hb q).isCompact) ?_
  intro z hz
  simp only [Function.mem_support,tensor,mul_ne_zero_iff] at hz
  exact ⟨subset_closure hz.1,subset_closure hz.2⟩

theorem tensor_partials (p : ScalarTest φ) (q : ScalarTest ψ) (a b : ℝ) (z : Plane) :
    dr (tensor a b φ ψ) z = a⁻¹ * tensor a b (deriv φ) ψ z ∧
    dy (tensor a b φ ψ) z = b⁻¹ * tensor a b φ (deriv ψ) z := by
  have l : HasFDerivAt (fun z : Plane => a⁻¹*z.1)
      (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasFDerivAt_fst (𝕜 := ℝ)).const_smul (a⁻¹)
  have r : HasFDerivAt (fun z : Plane => b⁻¹*z.2)
      (b⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (hasFDerivAt_snd (𝕜 := ℝ)).const_smul (b⁻¹)
  have f := (((p.1.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z l).mul
    ((q.1.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z r)).fderiv
  have e : fderiv ℝ (tensor a b φ ψ) z = _ := f
  rw [dr,dy,e]
  simp [tensor]; constructor <;> ring

theorem tensor_scale (ha : 0 < a) (hb : 0 < b) (φ ψ : ℝ → ℝ) (z : Plane) :
    tensor a b φ ψ (scale a b z) = φ z.1 * ψ z.2 := by
  simp [tensor,scale,ha.ne',hb.ne']

theorem test_scale (ha : 0 < a) (hb : 0 < b) (p : ScalarTest φ) (q : ScalarTest ψ)
    (v : Field) (i : Fin 2) :
    (∫ z, testProduct φ ψ i (scaleF ha hb v) z) =
      (a*b)⁻¹ * ∫ z, tensor a b φ ψ z * v z i := by
  have h := tensor_smooth ha hb p q
  let f := fun z => tensor a b φ ψ z * v z i
  have m : AEStronglyMeasurable f (Measure.map (scale a b) volume) :=
    (h.1.continuous.stronglyMeasurable.mul
      ((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable
        (Lp.stronglyMeasurable v))).aestronglyMeasurable
  have e := integral_map (scale_meas a b).aemeasurable m
  rw [scale_map ha hb,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at e
  refine (integral_congr_ae ?_).trans e.symm
  filter_upwards [scaleF_ae ha hb v] with z hz
  rw [testProduct,hz]
  unfold f
  rw [tensor_scale ha hb]

theorem tensor_zero {v : Field} {i j : Fin 2} {σ : ℝ} (h : Relation v i j σ)
    (ha : 0 < a) (hb : 0 < b) :
    TensorZero (scaleF ha hb v) i j (σ * (a/b)) := by
  intro φ ψ p q
  have e := h _ (tensor_smooth ha hb p q)
  simp_rw [(fun z => (tensor_partials p q a b z).1),(fun z => (tensor_partials p q a b z).2),
    mul_assoc a⁻¹,mul_assoc b⁻¹] at e
  rw [integral_const_mul,integral_const_mul] at e
  rw [test_scale ha hb p.diff q, test_scale ha hb p q.diff]
  field_simp at e ⊢
  linarith

theorem mode_scale {S : ℝ} (hs : 0 < S) (t k : ℝ) :
    2 * Real.pi * k * (δ S / length t) = Wave.κ S k t := by
  have := Real.pi_pos
  rw [length,Wave.κ,Wave.K,Real.exp_neg]; field_simp

theorem transformed_sol {S : ℝ} (hs : 0 < S) (t : ℝ) {v : Field} (hv : v ∈ sol) :
    ∀ᵐ k ∂μp, longitudinal hs t v k ∈ Wave.solK (Wave.κ S k t) := by
  have a : 0 < δ S := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  have m := tensor_zero (divergence hv) a (length_pos t)
  rw [one_mul] at m
  filter_upwards [tensor_modes m] with k h
  rw [mode_scale hs] at h
  exact sol_of_weak h

theorem transformed_grad {S : ℝ} (hs : 0 < S) (t : ℝ) {v : Field} {f : Plane → ℝ}
    (a : Smooth f) (hv : (v : Plane → Vec) =ᵐ[volume] grad f) :
    ∀ᵐ k ∂μp, ∀ w ∈ Wave.solK (Wave.κ S k t), ⟪longitudinal hs t v k,w⟫_ℂ = 0 := by
  have p : 0 < δ S := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  have m := tensor_zero (curl_free a hv) p (length_pos t)
  filter_upwards [tensor_modes m,ae_μp_pos] with k h hk
  rw [neg_one_mul,mul_neg,mode_scale hs,Complex.ofReal_neg,neg_mul_neg] at h
  exact fun w hw => gradient_orthogonal (Wave.κ_pos hs hk t) h hw
end Stagnation.Slices
