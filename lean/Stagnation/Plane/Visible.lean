import Stagnation.Plane.Integration

/-! A uniform L¹ bound for each differentiated pairing. The eᵗ in
longitudinal Plancherel is already in the physical test transform. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Wave Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {S k t : ℝ} {Φ : Plane → Vec} {v : Field} {u : ℝ → CField}

def visible (S k t : ℝ) (u : CField) (Φ : Plane → Vec) :=
  2*δ S*(modePair S k t u Φ).re

theorem visible_ae (hs : 0 < S) (p : Nice Φ) (h : ∀ᵐ k ∂μp, u k = longitudinal hs t v k) :
    ∀ᵐ k ∂μp, visible S k t (u k) Φ = 2*(δ S*Slices.length t) *
      (⟪longitudinal hs t (asField p) k,longitudinal hs t v k⟫_ℂ).re := by
  filter_upwards [mode_pair_ae hs p t,h] with k a b
  rw [visible,a,b,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]; ring

theorem visible_int (hs : 0 < S) (p : Nice Φ) (h : ∀ᵐ k ∂μp, u k = longitudinal hs t v k) :
    Integrable (fun k => visible S k t (u k) Φ) μp := by
  have e := MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
    (longitudinal hs t (asField p)) (longitudinal hs t v)
  exact (e.re.const_mul _).congr (EventuallyEq.symm (visible_ae hs p h))

theorem visible_eq (hs : 0 < S) (p : Nice Φ) (h : ∀ᵐ k ∂μp, u k = longitudinal hs t v k) :
    pair v Φ = ∫ k, visible S k t (u k) Φ ∂μp := by
  rw [pair_eq p,longitudinal_inner hs t,MeasureTheory.L2.inner_def,
    integral_congr_ae (show (fun k => visible S k t (u k) Φ) =ᵐ[μp] _ from visible_ae hs p h),
    integral_const_mul]
  exact congrArg (2*(δ S*Slices.length t) * ·)
    (integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      (longitudinal hs t (asField p)) (longitudinal hs t v))).symm

theorem visible_bound (hs : 0 < S) (p : Nice Φ) (h : ∀ᵐ k ∂μp, u k = longitudinal hs t v k) :
    (∫ k, ‖visible S k t (u k) Φ‖ ∂μp) ≤ ‖asField p‖^2 + ‖v‖^2 := by
  let a := longitudinal hs t (asField p)
  let b := longitudinal hs t v
  let C := 2*(δ S*Slices.length t)
  have cn : 0 < C := by have := mode_ds hs; have := length_pos t; unfold C; positivity
  have i := (Lp.memLp a).norm.integrable_sq
  have j := (Lp.memLp b).norm.integrable_sq
  have g : (∫ k, C*(‖a k‖^2+‖b k‖^2) ∂μp) = ‖asField p‖^2 + ‖v‖^2 := by
    rw [integral_const_mul,integral_add i j,← Slices.norm_sq,← Slices.norm_sq,
      longitudinal_norm hs t,longitudinal_norm hs t,mul_add]
  refine le_trans ?_ g.le
  refine integral_mono_ae (visible_int hs p h).norm ((i.add j).const_mul _) ?_
  filter_upwards [visible_ae hs p h] with k e
  change ‖visible S k t (u k) Φ‖ ≤ C*(‖a k‖^2+‖b k‖^2)
  rw [e,norm_mul,Real.norm_of_nonneg cn.le,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ cn.le
  refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
  change ‖a k‖*‖b k‖ ≤ _
  nlinarith [sq_nonneg (‖a k‖-‖b k‖)]

theorem visible_cont (hs : 0 < S) (p : Nice Φ) (k : ℝ) (c : ContinuousOn u (Ici 0)) :
    ContinuousOn (fun t => visible S k t (u t) Φ) (Ici 0) := by
  have a (i : Fin 2) : Continuous (packet hs (p.comp i) k) :=
    continuous_iff_continuousAt.mpr fun t => (packet_deriv hs (p.comp i) k t).continuousAt
  have b (i : Fin 2) : ContinuousOn
      (fun t => test (coord (u t) i) (proj S k t (part Φ i))) (Ici 0) := by
    simp_rw [← kernel_ip (packet_ae hs (p.comp i) k _)]
    exact (a i).continuousOn.inner (𝕜 := ℂ) ((coord_continuous i).comp_continuousOn c)
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ((b 0).add (b 1)))

structure RepresentsField (hs : 0 < S) (v : ℝ → Field) (u : ℝ → ℝ → CField) : Prop where
  cont : ContinuousOn v (Ici 0)
  mode : ∀ᵐ k ∂μp, ContinuousOn (u k) (Ici 0)
  eq : ∀ t ≥ 0, ∀ᵐ k ∂μp, u k t = longitudinal hs t (v t) k

theorem deriv_pair (hs : 0 < S) {v w : ℝ → Field} {a b : ℝ → ℝ → CField}
    (A : RepresentsField hs v a) (B : RepresentsField hs w b)
    {Ψ Χ : Plane → Vec} (p : Nice Φ) (q : Nice Ψ) (r : Nice Χ)
    (d : ∀ᵐ k ∂μp, ∀ t ≥ 0, HasDerivWithinAt (fun s => modePair S k s (a k s) Φ)
      (modePair S k t (a k t) Ψ + modePair S k t (b k t) Χ) (Ici 0) t)
    (ht : 0 ≤ t) : HasDerivWithinAt (fun s => pair (v s) Φ)
      (pair (v t) Ψ + pair (w t) Χ) (Ici 0) t := by
  let F := fun t k => visible S k t (a k t) Φ
  let G := fun t k => visible S k t (a k t) Ψ + visible S k t (b k t) Χ
  have iv (s : ℝ) (h : 0 ≤ s) := visible_int hs q (u := fun k => a k s) (A.eq s h)
  have iw (s : ℝ) (h : 0 ≤ s) := visible_int hs r (u := fun k => b k s) (B.eq s h)
  refine plane_deriv (f := F) (g := G) (G := fun s => pair (v s) Ψ + pair (w s) Χ)
    ?_ (fun s h => visible_int hs p (A.eq s h)) (fun s h => (iv s h).add (iw s h))
    ?_ (fun s h => visible_eq hs p (A.eq s h)) ?_ ?_ ht
  · filter_upwards [d,A.mode,B.mode] with k e i j
    refine ⟨(visible_cont hs q k i).add (visible_cont hs r k j),fun s h => ?_⟩
    have m := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s (e s h)
    refine (m.const_mul (2*δ S)).congr_deriv ?_
    simp [G,visible,mul_add]
  · intro T h
    obtain ⟨U,m⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (A.cont.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
    obtain ⟨V,n⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (B.cont.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
    refine ⟨‖asField q‖^2 + U^2 + (‖asField r‖^2+V^2),fun s h => ?_⟩
    have i := (iv s h.1).norm
    have j := (iw s h.1).norm
    have e := integral_mono ((iv s h.1).add (iw s h.1)).norm (i.add j)
      (show ∀ k, ‖visible S k s (a k s) Ψ + visible S k s (b k s) Χ‖ ≤
        ‖visible S k s (a k s) Ψ‖ + ‖visible S k s (b k s) Χ‖ from fun _ => norm_add_le _ _)
    erw [integral_add i j] at e
    exact e.trans (add_le_add ((visible_bound hs q (u := fun k => a k s) (A.eq s h.1)).trans
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (m s h) _) _))
      ((visible_bound hs r (u := fun k => b k s) (B.eq s h.1)).trans
        (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (n s h) _) _)))
  · intro s h
    unfold G
    rw [integral_add (iv s h) (iw s h)]
    exact congrArg₂ (· + ·) (visible_eq hs q (A.eq s h)) (visible_eq hs r (B.eq s h))
  simp_rw [pair_eq q,pair_eq r]
  exact (continuousOn_const.inner A.cont).add (continuousOn_const.inner B.cont)

end Stagnation.Cartesian
