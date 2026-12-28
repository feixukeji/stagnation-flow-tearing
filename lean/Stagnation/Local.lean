import Stagnation.Boundary

/-! Local control by the ground-state residual. The proof of quot_diff
is adapted from Tearing/Hardy.lean (Apache 2.0). -/
open MeasureTheory Set Filter Topology Tearing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation

/-- `v/F` changes by at most `(∫ F⁻²)^{1/2} Q(v)^{1/2}`. -/
theorem quot_diff {k : ℝ} (v : H10) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {B : ℝ} (hB : 0 ≤ B)
    (hBd : ∫ t in x..y, (G t ^ 2)⁻¹ ≤ B ^ 2) :
    ‖H1.f (v:H1) y / G y - H1.f (v:H1) x / G x‖ ≤ B * √(Qr k v) := by
  have hy : 0 < y := hx.trans_le hxy
  have hFc : ContinuousOn (fun t => (G t)⁻¹) (Icc x y) := fun t ht =>
    (G_cont.continuousAt.inv₀ (G_pos (hx.trans_le ht.1)).ne').continuousWithinAt
  have hgc : ContinuousOn logD (Icc x y) := fun t ht =>
    (logD_deriv (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  have hd' : ∀ t ∈ Icc x y, HasDerivAt (fun t => (G t)⁻¹) (-(deriv G t) / G t ^ 2) t := fun t ht =>
    ((show HasDerivAt G (deriv G t) t from (G_deriv t).congr_deriv (dG_eq t).symm)).fun_inv (G_pos (hx.trans_le ht.1)).ne'
  have hc1 : ContinuousOn (fun t => -(deriv G t) / G t ^ 2) (Icc x y) := fun t ht =>
    ((dG_cont.continuousAt.neg).div (G_cont.continuousAt.pow 2)
      (pow_ne_zero 2 (G_pos (hx.trans_le ht.1)).ne')).continuousWithinAt
  have hv := L2.intInt (H1.d (v:H1)) hx.le hy.le
  have key := ftc_mul (U := fun t => (((G t)⁻¹ : ℝ) : ℂ)) (V := H1.f (v:H1))
    (u := fun t => ((-(deriv G t) / G t ^ 2 : ℝ) : ℂ)) (v := H1.d (v:H1)) hxy
    (fun z hz => by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hd' t ⟨by rw [uIcc_of_le hz.1] at ht; exact ht.1,
          by rw [uIcc_of_le hz.1] at ht; exact ht.2.trans hz.2⟩)
        ((hc1.mono (by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right hz.2)).intervalIntegrable)]
      push_cast; ring)
    (fun z hz => by rw [← H1.f_sub_eq _ hx.le (hx.le.trans hz.1)]; ring)
    (Complex.continuous_ofReal.comp_continuousOn (by rw [uIcc_of_le hxy]; exact hc1)).intervalIntegrable
    hv
  obtain ⟨iG, eG⟩ := ground_state k v
  set err : ℝ → ℂ := fun t => H1.d (v:H1) t - logD t * H1.f (v:H1) t with hG
  have e1 : H1.f (v:H1) y / G y - H1.f (v:H1) x / G x = ∫ t in x..y, (((G t)⁻¹ : ℝ) : ℂ) * err t := by
    have : H1.f (v:H1) y / G y - H1.f (v:H1) x / G x = (((G y)⁻¹ : ℝ) : ℂ) * H1.f (v:H1) y -
      (((G x)⁻¹ : ℝ) : ℂ) * H1.f (v:H1) x := by push_cast; ring
    rw [this, key]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hxy] at ht
    have hF : (G t : ℂ) ≠ 0 := by exact_mod_cast (G_pos (hx.trans_le ht.1)).ne'
    simp only [hG, logD]; push_cast; field_simp; ring
  have hQ : ∫ t in Ioi (0:ℝ), ‖err t‖ ^ 2 ≤ Qr k v := by
    rw [eG]; have := mul_nonneg (sq_nonneg k) (sq_nonneg ‖H1.toL2 (v:H1)‖); linarith
  have hGm : MemLp err 2 (volume.restrict (Ioc x y)) := by
    have m1 : MemLp (H1.d (v:H1) : ℝ → ℂ) 2 (volume.restrict (Ioc x y)) := memLp_Ioc (L2.memLp _) hx.le
    have hc2 : ContinuousOn (fun t => (logD t : ℂ) * H1.f (v:H1) t) (Icc x y) :=
      (Complex.continuous_ofReal.comp_continuousOn hgc).mul (H1.f_continuous _).continuousOn
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
    exact m1.sub (MemLp.of_bound ((hc2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) K
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        hK t (Ioc_subset_Icc_self ht))))
  have hFm : MemLp (fun t => (G t)⁻¹) 2 (volume.restrict (Ioc x y)) := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
    exact MemLp.of_bound ((hFc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) K
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        hK t (Ioc_subset_Icc_self ht)))
  rw [e1, intervalIntegral.integral_of_le hxy]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc x y))
      (p := 2) (q := 2) (by constructor <;> norm_num) (f := fun t => (G t)⁻¹) (g := fun t => ‖err t‖)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        (inv_pos.2 (G_pos (hx.trans ht.1))).le)) (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa using hFm) (by simpa using hGm.norm)
  have e3 : ∫ t in Ioc x y, ‖(((G t)⁻¹ : ℝ) : ℂ) * err t‖ = ∫ t in Ioc x y, (G t)⁻¹ * ‖err t‖ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (G_pos (hx.trans ht.1))).le]
  rw [e3]
  refine h2.trans ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  have h4 : √(∫ t in Ioc x y, (G t)⁻¹ ^ 2) ≤ B := by
    rw [Real.sqrt_le_left hB, ← intervalIntegral.integral_of_le hxy]
    simpa only [inv_pow] using hBd
  have h5 : √(∫ t in Ioc x y, ‖err t‖ ^ 2) ≤ √(Qr k v) := by
    apply Real.sqrt_le_sqrt
    refine le_trans ?_ hQ
    exact setIntegral_mono_set iG (Eventually.of_forall fun _ => sq_nonneg _) (sub_ae (Ioc_sub' hx.le))
  exact mul_le_mul h4 h5 (Real.sqrt_nonneg _) hB

