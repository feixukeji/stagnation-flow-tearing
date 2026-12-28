import Stagnation.Reflection

/-! Vector-valued complexification and the range of the partial Fourier
transform of real fields. -/
open Set Filter Topology MeasureTheory FourierTransform
open scoped InnerProductSpace ComplexConjugate ENNReal
open Stagnation.Wave
noncomputable section
namespace Stagnation.Slices

def includeV : Vec →L[ℝ] CVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun i => (u i:ℂ))
      map_add' := fun u v => by ext i; change ((u i + v i:ℝ):ℂ) = _; rw [Complex.ofReal_add]; rfl
      map_smul' := fun r u => by
        ext i; change ((r * u i:ℝ):ℂ) = r • (u i:ℂ)
        rw [Complex.real_smul,Complex.ofReal_mul] }

def takeRealV : CVec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun i => (u i).re)
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun r u => by
        ext i; change (r • u i).re = r * (u i).re; simp }

def conjugateV : CVec →L[ℝ] CVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun i => conj (u i))
      map_add' := fun u v => by
        ext i; exact map_add (starRingEnd ℂ) (u i) (v i)
      map_smul' := fun r u => by
        ext i; change conj (r • u i) = r • conj (u i); simp [Complex.real_smul] }

theorem includeV_norm (u : Vec) : ‖includeV u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (·^2) (Complex.norm_real (u i))

theorem conjugateV_norm (u : CVec) : ‖conjugateV u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (·^2) (Complex.norm_conj (u i))

theorem conjugateV_real (u : Vec) : conjugateV (includeV u) = includeV u := by
  ext i; exact Complex.conj_ofReal (u i)
theorem conjugateV_conj (u : CVec) : conjugateV (conjugateV u) = u := by
  ext i; exact starRingEnd_self_apply (u i)
theorem conjugateV_anti (a : ℂ) (u : CVec) : conjugateV (a • u) = conj a • conjugateV u := by
  ext i; exact map_mul (starRingEnd ℂ) a (u i)
theorem conjugateV_fix {u : CVec} (h : conjugateV u = u) : includeV (takeRealV u) = u := by
  ext i
  have z : conj (u i) = u i := congrArg (fun v : CVec => v i) h
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp z).symm

def inc := includeV.compLpL 2 (volume : Measure ℝ)
def proj := takeRealV.compLpL 2 (volume : Measure ℝ)
def conjF := conjugateV.compLpL 2 (volume : Measure ℝ)

theorem lift_norm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (A : E →L[ℝ] F)
    (h : ∀ u, ‖A u‖ = ‖u‖) (u : L E) : ‖A.compLpL 2 volume u‖ = ‖u‖ := by
  have e : Isometry A := Isometry.of_dist_eq fun u v => by
    rw [dist_eq_norm,dist_eq_norm,← map_sub,h]
  exact ContinuousLinearMap.norm_compLp_of_isometry e u

theorem inc_norm (u : L Vec) : ‖inc u‖ = ‖u‖ := lift_norm _ includeV_norm u
theorem conjF_norm (u : CField) : ‖conjF u‖ = ‖u‖ := lift_norm _ conjugateV_norm u

theorem conjF_anti (a : ℂ) (u : CField) : conjF (a • u) = conj a • conjF u := by
  apply Lp.ext
  filter_upwards [conjugateV.coeFn_compLpL (a • u),conjugateV.coeFn_compLpL u,
    Lp.coeFn_smul a u,Lp.coeFn_smul (conj a) (conjF u)] with x h g b c
  unfold conjF at *
  rw [h,c,Pi.smul_apply,b,Pi.smul_apply,g,conjugateV_anti]

theorem conjF_conj (u : CField) : conjF (conjF u) = u := by
  apply Lp.ext
  filter_upwards [conjugateV.coeFn_compLpL (conjF u),conjugateV.coeFn_compLpL u] with x a b
  unfold conjF at *
  rw [a,b,conjugateV_conj]

theorem conjF_real (u : L Vec) : conjF (inc u) = inc u := by
  apply Lp.ext
  filter_upwards [conjugateV.coeFn_compLpL (inc u),includeV.coeFn_compLpL u] with x a b
  unfold inc conjF at *
  rw [a,b,conjugateV_real]

theorem conjF_fix {u : CField} (h : conjF u = u) : inc (proj u) = u := by
  apply Lp.ext
  filter_upwards [conjugateV.coeFn_compLpL u,includeV.coeFn_compLpL (proj u),takeRealV.coeFn_compLpL u]
    with x a b c
  unfold conjF at h
  rw [h] at a
  unfold proj inc at *
  rw [b,c,conjugateV_fix a.symm]

abbrev Transformed := L CField
def injectReal := inc.compLpL 2 (volume : Measure ℝ)
def realPart := proj.compLpL 2 (volume : Measure ℝ)
def reflect := conjF.compLpL 2 (volume : Measure ℝ)
def partialFT : Field →L[ℝ] Transformed :=
  ((Lp.fourierTransformₗᵢ ℝ CField).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    (injectReal.comp (fubini Vec).toContinuousLinearEquiv.toContinuousLinearMap)

theorem partial_norm (f : Field) : ‖partialFT f‖ = ‖f‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℝ CField) (injectReal (fubini Vec f))‖ = _
  rw [LinearIsometryEquiv.norm_map]
  exact (lift_norm inc inc_norm _).trans ((fubini Vec).norm_map f)

theorem partial_symm (f : Field) : reflect (partialFT f) = flip CField (partialFT f) := by
  let u := fubini Vec f
  apply (real_iff_symmetric conjF conjF_anti (injectReal u)).mp
  apply Lp.ext
  filter_upwards [conjF.coeFn_compLpL (injectReal u),inc.coeFn_compLpL u] with x a b
  unfold injectReal at *
  exact a.trans ((congrArg conjF b).trans ((conjF_real _).trans b.symm))

theorem partial_onto {v : Transformed} (h : reflect v = flip CField v) :
    ∃ f : Field, partialFT f = v := by
  obtain ⟨u,e⟩ := (Lp.fourierTransformₗᵢ ℝ CField).surjective v
  change 𝓕 u = v at e
  rw [← e] at h
  have q := (real_iff_symmetric conjF conjF_anti u).mpr h
  have i : injectReal (realPart u) = u := by
    apply Lp.ext
    filter_upwards [conjF.coeFn_compLpL u,inc.coeFn_compLpL (realPart u),
      proj.coeFn_compLpL u] with x a b c
    have z : conjF (u x) = u x := a.symm.trans (congrArg (fun w : Transformed => w x) q)
    unfold injectReal realPart at *
    rw [b,c,conjF_fix z]
  refine ⟨(fubini Vec).symm (realPart u),?_⟩
  change 𝓕 (injectReal (fubini Vec ((fubini Vec).symm (realPart u)))) = v
  rw [LinearIsometryEquiv.apply_symm_apply,i,e]
end Stagnation.Slices
