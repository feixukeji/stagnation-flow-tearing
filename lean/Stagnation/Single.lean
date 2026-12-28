import Stagnation.LineSpace

/-! Full-line potential representation with the exact physical norm. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation.Wave

theorem coord_add (u v : CField) (i : Fin 2) :
    coord (u+v) i = coord u i + coord v i := by
  apply Lp.ext
  filter_upwards [coord_ae (u+v) i,coord_ae u i,coord_ae v i,Lp.coeFn_add u v,
    Lp.coeFn_add (coord u i) (coord v i)] with x a b c d e
  rw [a,d,e,Pi.add_apply,Pi.add_apply,b,c]; rfl

theorem coord_smul (z : ℂ) (u : CField) (i : Fin 2) :
    coord (z • u) i = z • coord u i := by
  apply Lp.ext
  filter_upwards [coord_ae (z • u) i,coord_ae u i,Lp.coeFn_smul z u,
    Lp.coeFn_smul z (coord u i)] with x a b c d
  rw [a,c,d,Pi.smul_apply,Pi.smul_apply,b]; rfl

theorem coord_sq (u : CField) : ‖u‖^2 = ‖coord u 0‖^2 + ‖coord u 1‖^2 := by
  have e : ⟪u,u⟫_ℂ = ⟪coord u 0,coord u 0⟫_ℂ + ⟪coord u 1,coord u 1⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,
      ← integral_add (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (coord u 0) (coord u 0))
        (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (coord u 1) (coord u 1))]
    apply integral_congr_ae
    filter_upwards [coord_ae u 0,coord_ae u 1] with x a b
    rw [pair_inner,a,b,RCLike.inner_apply,RCLike.inner_apply]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  exact_mod_cast e

def pack (a b : LLn) : CField := (pair_mem (LLn.memLp a) (LLn.memLp b)).toLp _

theorem pack_ae (a b : LLn) : ∀ᵐ x ∂(volume : Measure ℝ), pack a b x = pairV (a x,b x) :=
  (pair_mem (LLn.memLp a) (LLn.memLp b)).coeFn_toLp

@[simp] theorem pack_fst (a b : LLn) : coord (pack a b) 0 = a := by
  apply Lp.ext
  filter_upwards [coord_ae (pack a b) 0,pack_ae a b] with x h e
  rw [h,e]; rfl

@[simp] theorem pack_snd (a b : LLn) : coord (pack a b) 1 = b := by
  apply Lp.ext
  filter_upwards [coord_ae (pack a b) 1,pack_ae a b] with x h e
  rw [h,e]; rfl

/-- (κg, ig'). Apply to ia to obtain (iκa, -a'). -/
def curl (κ : ℝ) (g : H1R) : CField :=
  pack ((κ:ℂ) • H1R.toL g) (Complex.I • H1R.d g)

@[simp] theorem curl_fst (κ : ℝ) (g : H1R) :
    coord (curl κ g) 0 = (κ:ℂ) • H1R.toL g := pack_fst _ _
@[simp] theorem curl_snd (κ : ℝ) (g : H1R) :
    coord (curl κ g) 1 = Complex.I • H1R.d g := pack_snd _ _

theorem curl_norm (κ : ℝ) (g : H1R) :
    ‖curl κ g‖^2 = ‖H1R.d g‖^2 + κ^2 * ‖H1R.toL g‖^2 := by
  rw [coord_sq,curl_fst,curl_snd,norm_smul,norm_smul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,add_comm]

theorem curl_mem (κ : ℝ) (g : H1R) : curl κ g ∈ solK κ := by
  rw [solK_iff,curl_fst,curl_snd]
  refine ⟨(κ:ℂ) • g,⟨map_smul _ _ _,?_⟩,fun u h => H1R.toL_injective
    (h.1.trans (map_smul _ _ _).symm)⟩
  rw [map_smul,smul_smul,show -Complex.I*(κ:ℂ)*Complex.I = κ by
    rw [mul_right_comm,neg_mul,Complex.I_mul_I]; ring]

def curlL (κ : ℝ) : H1R →L[ℂ] solK κ :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨curl κ g,curl_mem _ _⟩
      map_add' := fun u v => by
        apply Subtype.ext
        change curl κ (u+v) = curl κ u + curl κ v
        apply coord_ext <;> rw [coord_add] <;> simp [smul_add]
      map_smul' := fun z u => by
        apply Subtype.ext
        change curl κ (z • u) = z • curl κ u
        apply coord_ext <;> rw [coord_smul] <;> simp [smul_comm _ z] }
    (1+|κ|) fun g => by
      change ‖curl κ g‖ ≤ _
      apply le_of_sq_le_sq _ (by positivity)
      rw [curl_norm,mul_pow,H1R.norm_sq]
      have e : κ^2 ≤ (1+|κ|)^2 := by nlinarith [abs_nonneg κ,sq_abs κ]
      have a : 1 ≤ (1+|κ|)^2 := by nlinarith [abs_nonneg κ]
      linarith [mul_le_mul_of_nonneg_right e (sq_nonneg ‖H1R.toL g‖),
        mul_le_mul_of_nonneg_right a (sq_nonneg ‖H1R.d g‖)]

theorem curl_bij {κ : ℝ} (hk : 0 < κ) : Function.Bijective (curlL κ) := by
  have p : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  constructor
  · intro x y e
    have h : curl κ x = curl κ y := congrArg Subtype.val e
    have a := congrArg (fun v => coord v 0) h
    simp only [curl_fst] at a
    exact H1R.toL_injective (smul_right_injective _ p a)
  intro v
  obtain ⟨u,⟨a,b⟩,-⟩ := (solK_iff κ v).mp v.2
  refine ⟨(κ:ℂ)⁻¹ • u,Subtype.ext ?_⟩
  change curl κ ((κ:ℂ)⁻¹ • u) = v.val
  apply coord_ext
  · rw [curl_fst,map_smul,a,smul_inv_smul₀ p]
  rw [curl_snd,map_smul,b,smul_smul,smul_smul]
  have e : Complex.I * (κ:ℂ)⁻¹ * (-Complex.I * κ) = 1 := by
    field_simp; rw [Complex.I_sq,neg_neg]
  rw [e,one_smul]

instance complete_solK (κ : ℝ) : CompleteSpace (solK κ) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

def potentialEquiv {κ : ℝ} (hk : 0 < κ) : H1R ≃L[ℂ] solK κ :=
  ContinuousLinearEquiv.ofBijective (curlL κ)
    (LinearMap.ker_eq_bot.mpr (curl_bij hk).1) (LinearMap.range_eq_top.mpr (curl_bij hk).2)

theorem curl_sides (κ : ℝ) (u : H1R) :
    ‖curl κ u‖^2 = nk2 κ (H1R.RP u) + nk2 κ (H1R.RM u) := by
  rw [curl_norm,LLn.norm_sq,LLn.norm_sq]
  simp only [nk2,H1R.d_RP,H1R.d_RM,H1R.toL2_RP,H1R.toL2_RM,norm_neg]; ring
end Stagnation.Wave
