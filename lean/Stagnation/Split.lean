import Stagnation.Single
import Stagnation.Uniform

/-! Linear equivalence of the physical solenoidal space and the two
half-line energy spaces, with the exact factor of two in squared norms. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Wave

abbrev Even := (⊤ : Submodule ℂ H1)
abbrev Blocks := (Even × H10) × (H10 × Even)

def halves : H1R →L[ℂ] (Even × H10) :=
  (((2:ℂ)⁻¹ • (H1R.RP + H1R.RM)).codRestrict Even (fun _ => Submodule.mem_top)).prod
    (((2:ℂ)⁻¹ • (H1R.RP - H1R.RM)).codRestrict H10 (fun u => by
      rw [mem_H10,smul_apply,sub_apply,H1.f_smul,H1.f_sub,H1R.trace]; ring))

theorem halves_left (u : H1R) :
    (halves u).1.val + (halves u).2.val = H1R.RP u := by
  change (2:ℂ)⁻¹ • (H1R.RP u + H1R.RM u) + (2:ℂ)⁻¹ • (H1R.RP u - H1R.RM u) = _
  module

theorem halves_right (u : H1R) :
    (halves u).1.val - (halves u).2.val = H1R.RM u := by
  change (2:ℂ)⁻¹ • (H1R.RP u + H1R.RM u) - (2:ℂ)⁻¹ • (H1R.RP u - H1R.RM u) = _
  module

theorem halves_bij : Function.Bijective halves := by
  constructor
  · intro u v h
    apply H1R.ext_sides
    · rw [← halves_left,← halves_left v,h]
    rw [← halves_right,← halves_right v,h]
  rintro ⟨a,b⟩
  have h : H1.f (a.val+b.val) 0 = H1.f (a.val-b.val) 0 := by
    rw [H1.f_add,H1.f_sub, mem_H10.mp b.2]; ring
  obtain ⟨u,hu,hv⟩ := H1R.glue _ _ h
  refine ⟨u,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change (2:ℂ)⁻¹ • (H1R.RP u + H1R.RM u) = a.val
    rw [hu,hv]; module
  change (2:ℂ)⁻¹ • (H1R.RP u - H1R.RM u) = b.val
  rw [hu,hv]; module

def parity : H1R ≃L[ℂ] (Even × H10) :=
  ContinuousLinearEquiv.ofBijective halves (LinearMap.ker_eq_bot.mpr halves_bij.1)
    (LinearMap.range_eq_top.mpr halves_bij.2)

def phase : H1R ≃L[ℂ] H1R where
  toFun := fun v => Complex.I • v
  invFun := fun v => (-Complex.I) • v
  left_inv := by intro v; dsimp only; rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  right_inv := by intro v; dsimp only; rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  map_add' := fun _ _ => smul_add _ _ _
  map_smul' := fun _ _ => smul_comm _ _ _
  continuous_toFun := (continuous_const (y := Complex.I)).smul (continuous_id (X := H1R))
  continuous_invFun := (continuous_const (y := -Complex.I)).smul (continuous_id (X := H1R))

abbrev Pair (κ : ℝ) := WithLp 2 (solK κ × solK κ)
def asFields (κ : ℝ) (v : Pair κ) : State := WithLp.toLp 2 (v.fst.val,v.snd.val)

/-- Variable order a,g on the potential side, v,b on the physical side. -/
def potentialPair {κ : ℝ} (hk : 0 < κ) : (H1R × H1R) ≃L[ℂ] Pair κ :=
  (ContinuousLinearEquiv.prodComm ℂ H1R H1R).trans
    (((potentialEquiv hk).prodCongr (phase.trans (potentialEquiv hk))).trans
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm)

theorem potentials {κ : ℝ} (hk : 0 < κ) (u : H1R × H1R) :
    asFields κ (potentialPair hk u) = WithLp.toLp 2 (curl κ u.2,curl κ (Complex.I • u.1)) := rfl

def blockPair : (H1R × H1R) ≃L[ℂ] Blocks :=
  (parity.prodCongr (parity.trans (ContinuousLinearEquiv.prodComm ℂ Even H10))).trans
    (ContinuousLinearEquiv.prodProdProdComm ℂ Even H10 H10 Even)

def toBlocks {κ : ℝ} (hk : 0 < κ) : Pair κ ≃L[ℂ] Blocks := (potentialPair hk).symm.trans blockPair

def blockSq (κ : ℝ) (z : Blocks) :=
  nk2 κ z.1.1 + nk2 κ z.1.2 + (nk2 κ z.2.1 + nk2 κ z.2.2)

theorem curl_phase (κ : ℝ) (u : H1R) : ‖curl κ (Complex.I • u)‖^2 = ‖curl κ u‖^2 := by
  rw [curl_norm,curl_norm,map_smul,map_smul,norm_smul,norm_smul,Complex.norm_I,one_mul,one_mul]

theorem curl_split (κ : ℝ) (u : H1R) :
    ‖curl κ u‖^2 = 2*(nk2 κ (halves u).1 + nk2 κ (halves u).2) := by
  rw [curl_sides,← halves_left,← halves_right]
  simp only [nk2,map_add,map_sub]
  linear_combination parallelogram_law_with_norm ℂ (H1.d (halves u).1) (H1.d (halves u).2)
    + κ^2 * parallelogram_law_with_norm ℂ (H1.toL2 (halves u).1) (H1.toL2 (halves u).2)

theorem physical_norm {κ : ℝ} (hk : 0 < κ) (v : Pair κ) :
    ‖v‖^2 = 2 * blockSq κ (toBlocks hk v) := by
  obtain ⟨u,rfl⟩ := (potentialPair hk).surjective v
  rw [toBlocks,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖curl κ u.2‖^2 + ‖curl κ (Complex.I • u.1)‖^2 =
    2*(nk2 κ (halves u.1).1 + nk2 κ (halves u.2).2 +
      (nk2 κ (halves u.1).2 + nk2 κ (halves u.2).1))
  rw [curl_phase,curl_split,curl_split]; ring

theorem κ_pos {S k : ℝ} (hs : 0 < S) (hk : 0 < k) (t : ℝ) : 0 < κ S k t :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs)) (mul_pos hk (Real.exp_pos _))

theorem initial_norm {S k : ℝ} (hs : 0 < S) (hk : 0 < k) (v : Initial S k) :
    ‖v‖^2 = 2 * (Comoving.physicalSq S k 0 (toBlocks (κ_pos hs hk 0) v).1 +
      Comoving.physicalSq S k 0 (toBlocks (κ_pos hs hk 0) v).2) := by
  have z : Comoving.clock 0 = 0 := by simp [Comoving.clock]
  have e := Comoving.c_eq S k (le_refl 0)
  rw [z,neg_zero,Real.exp_zero,mul_one] at e
  rw [physical_norm (κ_pos hs hk 0)]
  simp only [Comoving.physicalSq,z,Real.exp_zero,one_mul,Comoving.total,e]
  rfl
end Stagnation.Wave
