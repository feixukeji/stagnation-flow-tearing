import Stagnation.Single

/-! Returning from the material coordinate ξ to x at fixed time. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Wave

variable {s : ℝ}

theorem dilate_ae (hs : 0 < s) {p : ℝ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ x ∂(volume : Measure ℝ), p (s*x) := by
  rw [ae_iff] at h ⊢
  change volume ((fun x => s*x) ⁻¹' {x | ¬p x}) = 0
  rw [Real.volume_preimage_mul_left hs.ne',h,mul_zero]

set_option maxHeartbeats 700000 in
theorem dilate_mem (hs : 0 < s) (g : LLn) : MemLp (fun x => g (s*x)) 2 volume := by
  have m := (LLn.memLp g).aestronglyMeasurable
  have a : AEStronglyMeasurable (fun x => g (s*x)) volume :=
    ⟨fun x => m.mk g (s*x), m.stronglyMeasurable_mk.comp_measurable
      (measurable_const.mul measurable_id),dilate_ae hs (p := fun x => g x = m.mk g x) m.ae_eq_mk⟩
  exact (memLp_two_iff_integrable_sq_norm a).mpr
    (((LLn.memLp g).norm.integrable_sq).comp_mul_left' hs.ne')

def D (hs : 0 < s) (u : LLn) : LLn := (dilate_mem hs u).toLp _
theorem D_ae (hs : 0 < s) (u : LLn) : ∀ᵐ x ∂(volume : Measure ℝ), D hs u x = u (s*x) :=
  (dilate_mem hs u).coeFn_toLp

theorem LL_sq (f : LLn) : ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : (∫ x, ⟪f x,f x⟫_ℂ) = ((∫ x, ‖f x‖^2 : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    ext x
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [e] at h
  have h' := congrArg Complex.re h
  norm_cast at h'

theorem D_sq (hs : 0 < s) (u : LLn) : ‖D hs u‖^2 = s⁻¹*‖u‖^2 := by
  rw [LL_sq,LL_sq,← abs_of_pos (inv_pos.mpr hs),← smul_eq_mul,
    ← Measure.integral_comp_mul_left (fun x => ‖u x‖^2)]
  apply integral_congr_ae
  filter_upwards [D_ae hs u] with x e
  rw [e]

def stretch (hs : 0 < s) (u : H1R) : H1R :=
  ⟨WithLp.toLp 2 (D hs (H1R.toL u),(s:ℂ) • D hs (H1R.d u)),by
    obtain ⟨a,b⟩ := u.2
    change ∀ᵐ x ∂(volume : Measure ℝ), H1R.toL u x = a + ∫ t in (0:ℝ)..x, H1R.d u t at b
    refine ⟨a,?_⟩
    filter_upwards [D_ae hs (H1R.toL u),dilate_ae hs b] with x h e
    change D hs _ x = a + ∫ t in (0:ℝ)..x, ((s:ℂ) • D hs (H1R.d u) : LLn) t
    rw [h,e]
    congr 1
    have k := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := x) (H1R.d u) s
    rw [mul_zero] at k
    rw [← k,← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Lp.coeFn_smul (s:ℂ) (D hs (H1R.d u)),D_ae hs (H1R.d u)] with t i j _
    rw [i,Pi.smul_apply,j]
    exact (Complex.coe_smul s _).symm⟩

theorem stretch_val (hs : 0 < s) (u : H1R) : H1R.toL (stretch hs u) = D hs (H1R.toL u) := rfl
theorem stretch_dx (hs : 0 < s) (u : H1R) :
    H1R.d (stretch hs u) = (s:ℂ) • D hs (H1R.d u) := rfl

theorem stretch_norm (hs : 0 < s) (u : H1R) :
    ‖stretch hs u‖^2 = s⁻¹ * ‖H1R.toL u‖^2 + s * ‖H1R.d u‖^2 := by
  rw [H1R.norm_sq,stretch_val,stretch_dx,D_sq,norm_smul,mul_pow,D_sq,
    Complex.norm_real,Real.norm_of_nonneg hs.le]
  field_simp

def stretchL (hs : 0 < s) : H1R →L[ℂ] H1R :=
  LinearMap.mkContinuous
    { toFun := stretch hs
      map_add' := fun u v => by
        apply H1R.toL_injective
        rw [stretch_val,map_add,map_add,stretch_val,stretch_val]
        apply Lp.ext
        filter_upwards [D_ae hs (H1R.toL u+H1R.toL v),D_ae hs (H1R.toL u),D_ae hs (H1R.toL v),
          Lp.coeFn_add (D hs (H1R.toL u)) (D hs (H1R.toL v)),
          dilate_ae hs (Lp.coeFn_add (H1R.toL u) (H1R.toL v))] with x a b c d e
        rw [a,d,Pi.add_apply,b,c,e]; rfl
      map_smul' := fun a u => by
        change stretch hs (a • u) = a • stretch hs u
        apply H1R.toL_injective
        rw [stretch_val,map_smul,map_smul,stretch_val]
        apply Lp.ext
        filter_upwards [D_ae hs (a • H1R.toL u), D_ae hs (H1R.toL u),
          Lp.coeFn_smul a (D hs (H1R.toL u)),dilate_ae hs (Lp.coeFn_smul a (H1R.toL u))]
          with x b c d e
        rw [b,d,Pi.smul_apply,c,e]; rfl }
    (√(s⁻¹+s)) fun u => by
      change ‖stretch hs u‖ ≤ _
      apply le_of_sq_le_sq _ (by positivity)
      rw [stretch_norm,mul_pow,Real.sq_sqrt (by positivity),H1R.norm_sq]
      linarith [show 0 ≤ s⁻¹ * ‖H1R.d u‖^2 by positivity,
        show 0 ≤ s * ‖H1R.toL u‖^2 by positivity]

theorem stretch_one (u : H1R) : stretchL one_pos u = u := by
  apply H1R.toL_injective
  apply Lp.ext
  change (D one_pos (H1R.toL u) : ℝ → ℂ) =ᵐ[volume] H1R.toL u
  filter_upwards [D_ae one_pos (H1R.toL u)] with t e using e.trans (by rw [one_mul])

theorem stretch_curl (hs : 0 < s) (k : ℝ) (u : H1R) :
    ‖curl k (stretchL hs u)‖^2 = s * ‖curl (k/s) u‖^2 := by
  change ‖curl k (stretch hs u)‖^2 = _
  rw [curl_norm,curl_norm,stretch_val,stretch_dx,norm_smul,mul_pow,D_sq,D_sq,
    Complex.norm_real,Real.norm_of_nonneg hs.le]
  field_simp

end Stagnation.Wave
