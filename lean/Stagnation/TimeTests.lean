import Stagnation.FullTest

/-! Differentiating a transported test in L². A compact set, uniform on
a neighborhood of the time, supports both the test and its derivative. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Wave

def Good (φ : ℝ → ℂ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

theorem Good.dd {φ : ℝ → ℂ} (h : Good φ) : Good (deriv φ) :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2,h.2.deriv⟩

theorem Good.der {φ : ℝ → ℂ} (h : Good φ) (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
  ((contDiff_infty_iff_deriv.mp h.1).1 x).hasDerivAt

def gen (n : ℕ) (φ : ℝ → ℂ) (x : ℝ) := -((n:ℂ)*φ x + x*deriv φ x)

theorem Good.gen_good {φ : ℝ → ℂ} (h : Good φ) (n : ℕ) : Good (gen n φ) := by
  refine ⟨((contDiff_const.mul h.1).add
    (Complex.ofRealCLM.contDiff.mul h.dd.1)).neg,?_⟩
  exact ((h.2.mul_left (f := fun _ => (n:ℂ))).add
    (h.dd.2.mul_left (f := fun x : ℝ => (x:ℂ)))).neg

theorem Good.adv {φ : ℝ → ℂ} (h : Good φ) : Good (transport φ) := by
  simpa only [show gen 1 φ = transport φ by funext x; simp [gen,transport]] using h.gen_good 1

theorem Good.adv_der {φ : ℝ → ℂ} (h : Good φ) : deriv (transport φ) = gen 2 (deriv φ) := by
  funext x
  have e := ((h.der x).fun_add ((hasDerivAt_id' x).ofReal_comp.fun_mul (h.dd.der x))).fun_neg
  exact e.deriv.trans (by unfold gen; push_cast; ring)

theorem slope_bound {u w : ℝ → ℂ} {s t M : ℝ} (hne : s ≠ t)
    (hu : ∀ x, HasDerivAt u (w x) x) (h : ∀ x ∈ Icc (t-1) (t+1), ‖w x‖ ≤ M)
    (hs : s ∈ Icc (t-1) (t+1)) : ‖slope u t s‖ ≤ M := by
  have d := (convex_Icc (t-1) (t+1)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hu x).differentiableAt) (fun x hx => by rw [(hu x).deriv]; exact h x hx)
    (show t ∈ Icc _ _ by constructor <;> linarith) hs
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
    mul_comm]
  exact d

set_option maxHeartbeats 600000 in
theorem derivative_L2 {u v : ℝ → LLn} {f g : ℝ → ℝ → ℂ}
    (ef : ∀ t, ∀ᵐ x ∂(volume : Measure ℝ), u t x = f t x)
    (eg : ∀ t, ∀ᵐ x ∂(volume : Measure ℝ), v t x = g t x)
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (d : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) (t : ℝ)
    {R : ℝ} (hR : 0 < R) (b : ∀ s ∈ Icc (t-1) (t+1), ∀ x, R ≤ |x| → f s x = 0 ∧ g s x = 0) :
    HasDerivAt u (v t) t := by
  let A := Icc (t-1) (t+1)
  let K := Icc (-R) R
  have k : IsCompact K := isCompact_Icc
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod k : IsCompact (A ×ˢ K)).exists_bound_of_continuousOn
    cg.continuousOn
  let w := fun s x => ‖slope (fun r => f r x) t s - g t x‖^2
  have l : Tendsto (fun s => ∫ x, w s x) (𝓝[≠] t) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K.indicator (fun _ => (M+M)^2)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun s => ?_
      have c : ∀ y, Continuous (fun x => f y x) := fun y =>
        cf.comp ((continuous_const (y := y)).prodMk (continuous_id (X := ℝ)))
      have a : Continuous (fun x => g t x) :=
        cg.comp ((continuous_const (y := t)).prodMk (continuous_id (X := ℝ)))
      have h : Continuous (w s) := by
        simp only [w,slope_def_module]
        exact ((continuous_const.smul ((c s).sub (c t))).sub a).norm.pow 2
      exact h.aestronglyMeasurable
    · have ha : t ∈ A := by constructor <;> linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))] with s ne hs
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases p : x ∈ K
      · rw [indicator_of_mem p]
        apply pow_le_pow_left₀ (norm_nonneg _)
        refine norm_sub_le_of_le ?_ (hM (t,x) ⟨ha,p⟩)
        exact slope_bound (w := fun y => g y x) ne (fun y => d y x)
          (fun y hy => hM (y,x) ⟨hy,p⟩) hs
      have xp : R ≤ |x| := le_of_not_ge fun h => p (abs_le.mp h)
      simp only [indicator_of_notMem p,slope_def_module,(b t ha x xp).1,(b t ha x xp).2,
        (b s hs x xp).1,sub_self,smul_zero,norm_zero]
      norm_num
    · exact (integrable_indicator_iff k.measurableSet).mpr
        (integrableOn_const k.measure_lt_top.ne)
    exact Eventually.of_forall fun x => by
      simpa only [w,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
        (((d t x).tendsto_slope.sub_const (g t x)).norm.pow 2)
  rw [integral_zero] at l
  have ll := l.sqrt
  rw [Real.sqrt_zero] at ll
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  refine ll.congr fun s => ?_
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),LL_sq]
  congr 1
  apply integral_congr_ae
  rw [slope_def_module]
  filter_upwards [Lp.coeFn_sub ((s-t)⁻¹ • (u s-u t)) (v t),
    Lp.coeFn_smul ((s-t)⁻¹) (u s-u t),Lp.coeFn_sub (u s) (u t),ef s,ef t,eg t]
    with x e a c p q r
  simp only [w,e,a,c,p,q,r,Pi.smul_apply,Pi.sub_apply,slope_def_module]

end Stagnation.Wave
