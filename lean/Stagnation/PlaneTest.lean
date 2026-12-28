import MathlibImports
import Stagnation.SolCriteria

/-! Distributional divergence and curl. The rotated test is used to
prove the converse direction of the Fourier characterization. -/
open Set MeasureTheory Filter Topology Tearing
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Stagnation.Slices

def Smooth (φ : Plane → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def Relation (v : Field) (i j : Fin 2) (σ : ℝ) : Prop :=
  ∀ φ, Smooth φ →
    (∫ z, dr φ z * v z i) + σ * (∫ z, dy φ z * v z j) = 0

variable {φ ψ : Plane → ℝ} {v : Field}

theorem Smooth.d (p : Smooth φ) (a : Plane) :
    Smooth (fun x => fderiv ℝ φ x a) :=
  ⟨(p.1.fderiv_right (by simp)).clm_apply contDiff_const,p.2.fderiv_apply ℝ a⟩

theorem Smooth.r (p : Smooth φ) : Smooth (dr φ) := p.d _
theorem Smooth.y (p : Smooth φ) : Smooth (dy φ) := p.d _
theorem Smooth.mem (p : Smooth φ) : MemLp φ 2 volume :=
  p.1.continuous.memLp_of_hasCompactSupport p.2

theorem Smooth.mixed (p : Smooth φ) (z : Plane) :
    dr (dy φ) z = dy (dr φ) z := by
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := p.1.fderiv_right (by simp)
  have e : ∀ a b : Plane, fderiv ℝ (fun t => fderiv ℝ φ t a) z b =
      fderiv ℝ (fderiv ℝ φ) z b a := by
    intro a b
    rw [fderiv_clm_apply (h.differentiable (by simp) z) (differentiableAt_const a)]
    simp
  unfold dr dy
  rw [e,e]
  exact (p.1.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem Smooth.mul_ibp (p : Smooth φ) (q : Smooth ψ) (a : Plane) :
    (∫ z, φ z * fderiv ℝ ψ z a) = -(∫ z, fderiv ℝ φ z a * ψ z) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((p.d a).mem.integrable_mul q.mem) (p.mem.integrable_mul (q.d a).mem)
    (p.mem.integrable_mul q.mem) (fun z _ => p.1.differentiable (by simp) z)
    (fun z _ => q.1.differentiable (by simp) z)

theorem Smooth.grad_mem (p : Smooth φ) : MemLp (grad φ) 2 volume := by
  have c : Continuous (grad φ) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact p.r.1.continuous
    exact p.y.1.continuous
  apply c.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (p.r.2.isCompact.union p.y.2.isCompact)
  intro z hz
  by_contra h
  have a := image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (dr φ) from
    fun e => h (Or.inl e))
  have b := image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (dy φ) from
    fun e => h (Or.inr e))
  apply hz
  ext i
  fin_cases i
  · exact a
  exact b

theorem divergence (hv : v ∈ sol) : Relation v 0 1 1 := by
  intro φ p
  let u := p.grad_mem.toLp _
  have e : ⟪u,v⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hv _
    (Submodule.subset_span ⟨φ,p.1,p.2,p.grad_mem.coeFn_toLp⟩)
  rw [MeasureTheory.L2.inner_def] at e
  rw [one_mul]
  erw [← integral_add (p.r.mem.integrable_mul (component_mem v 0))
    (p.y.mem.integrable_mul (component_mem v 1))]
  refine (integral_congr_ae ?_).trans e
  filter_upwards [p.grad_mem.coeFn_toLp] with z h
  rw [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply,
    show u z = _ from h]
  rfl

theorem curl_free (p : Smooth φ) (e : (v : Plane → Vec) =ᵐ[volume] grad φ) :
    Relation v 1 0 (-1) := by
  intro ψ q
  have a : (∫ z, dr ψ z * v z 1) = -(∫ z, dy (dr ψ) z * φ z) := by
    refine (integral_congr_ae ?_).trans (q.r.mul_ibp p (0,1))
    filter_upwards [e] with z h
    rw [h]; rfl
  have b : (∫ z, dy ψ z * v z 0) = -(∫ z, dr (dy ψ) z * φ z) := by
    refine (integral_congr_ae ?_).trans (q.y.mul_ibp p (1,0))
    filter_upwards [e] with z h
    rw [h]; rfl
  rw [a,b]
  simp_rw [q.mixed]
  ring

end Stagnation.Slices
