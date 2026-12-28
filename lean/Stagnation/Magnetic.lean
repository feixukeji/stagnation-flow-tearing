import Stagnation.Testing

/-! Exact magnetic terms under the time-dependent change of variables. -/
open Set MeasureTheory Tearing
open scoped ContDiff ComplexConjugate InnerProductSpace
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

variable {S k t : ℝ} {φ : ℝ → ℂ}

theorem F_smooth : ContDiff ℝ ∞ F := by
  let f := fun x : ℝ => Real.exp (x^2/2)
  let a := fun x => ∫ z in (0:ℝ)..x, f z
  have c : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have d : ∀ x, HasDerivAt a (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (c.continuous.intervalIntegrable _ _)
      c.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuous.continuousAt
  have u : ContDiff ℝ ∞ a := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (d x).differentiableAt, by rw [show deriv a = f from funext fun x => (d x).deriv]; exact c⟩
  exact contDiff_const.mul ((by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-(x^2)/2))).mul u)

theorem Good.mag (h : Good φ) : Good (mulF φ) :=
  ⟨(Complex.ofRealCLM.contDiff.comp F_smooth).mul h.1,
    h.2.mul_left (f := fun x => (F x:ℂ))⟩

theorem F_cast_der (x : ℝ) :
    HasDerivAt (fun y => (F y:ℂ)) (Complex.ofReal (deriv F x)) x :=
  (F_deriv x).differentiableAt.hasDerivAt.ofReal_comp

theorem mag_der (h : Good φ) :
    deriv (mulF φ) = fun x => Complex.ofReal (deriv F x)*φ x + F x * deriv φ x :=
  funext fun x => ((F_cast_der x).fun_mul (h.der x)).deriv

theorem force_eq (h : Good φ) (b x : ℝ) : force b φ x =
    (b:ℂ)^2 * (F x * φ x) - deriv (mulF (deriv φ)) x -
      Complex.ofReal (deriv F x) * deriv φ x := by
  have c := (contDiff_infty_iff_deriv.mp F_smooth).2
  have e := (((contDiff_infty_iff_deriv.mp c).1 x).hasDerivAt.ofReal_comp.fun_mul (h.der x)).fun_add
    ((F_cast_der x).fun_mul (h.dd.der x))
  rw [force,L,mag_der h,e.deriv,mag_der h.dd,mulF]
  ring

theorem test_mag (ht : 0 ≤ t) (u : H1R) (p : Good φ) :
    test (pulled t u) (mulF φ) = mag (clock t) (probe p t) u := by
  rw [test_eq,mag,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_val p t,mulR_ae (B_bdd (clock t)) (H1R.toL u)] with x h e
  simp only [RCLike.inner_apply,h,e,mulF,pull,B,r,time_clock ht,pow_one,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem mag_probe (ht : 0 ≤ t) (p : Good φ) :
    mulR (B (clock t)) (H1R.toL (probe p t)) = H1R.toL (probe p.mag t) := by
  apply Lp.ext
  filter_upwards [probe_val p t,mulR_ae (B_bdd (clock t)) (H1R.toL (probe p t)),
    probe_val p.mag t] with x h e m
  simp only [h,e,m,mulF,pull,B,r,time_clock ht,pow_one,map_mul,Complex.conj_ofReal]
  ring

theorem Bx_clock (ht : 0 ≤ t) (x : ℝ) :
    Bx (clock t) x = Real.exp (-t) * deriv F (Real.exp (-t)*x) := by
  have e : B (clock t) = fun y => F (Real.exp (-t)*y) := by
    funext y; rw [B,r,time_clock ht]
  rw [Bx,e]
  have d := (F_deriv (Real.exp (-t)*x)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).const_mul (Real.exp (-t)))
  exact d.deriv.trans (by ring)

theorem stress_parts (ht : 0 ≤ t) (p : Good φ) (u : H1R) :
    ⟪H1R.d (probe p t),mulR (B (clock t)) (H1R.d u)⟫_ℂ =
      -((Real.exp (-t):ℂ)^2 *
        ⟪H1R.toL (probe (p.dd.mag.dd) t),H1R.toL u⟫_ℂ) := by
  have e := H1R.ibp_inner u (probe p.dd.mag t)
  rw [probe_d p.dd.mag,inner_smul_left,Complex.conj_ofReal] at e
  rw [← mulR_symm (B_bdd _),probe_d p,map_smul,mag_probe ht,inner_smul_left,Complex.conj_ofReal]
  linear_combination (Real.exp (-t):ℂ)*e

theorem stress_value (S k : ℝ) (ht : 0 ≤ t) (p : Good φ) (u : H1R) :
    (Real.exp (2*t):ℂ) * stress (c S k (clock t)) (clock t) (probe p t) u =
    test (pulled t u) (force (κ S k t) φ) := by
  let v := probe p t
  let f := probe p.dd.mag.dd t
  let r := (Real.exp (-t):ℂ)
  let a := (κ S k t:ℂ)
  have j : ((c S k (clock t)):ℂ) = a^2*r^2 := by
    rw [c_eq S k ht,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow]
  let w : LLn := (-(r^2) • H1R.toL f - mulR (Bx (clock t)) (H1R.d v)) +
    (a^2*r^2) • mulR (B (clock t)) (H1R.toL v)
  have e : stress (c S k (clock t)) (clock t) v u = ⟪w,H1R.toL u⟫_ℂ := by
    unfold stress mag w
    rw [j,inner_add_left,inner_sub_left,inner_smul_left,inner_smul_left,
      mulR_symm (Bx_bdd _),mulR_symm (B_bdd _)]
    unfold v f r a
    rw [stress_parts ht p]
    simp only [map_neg,map_pow,map_mul,Complex.conj_ofReal]; ring
  change (Real.exp (2*t):ℂ) * stress _ _ v _ = _
  rw [e,MeasureTheory.L2.inner_def,← integral_const_mul,test_eq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (-(r^2) • H1R.toL f - mulR (Bx (clock t)) (H1R.d v))
      ((a^2*r^2) • mulR (B (clock t)) (H1R.toL v)),
    Lp.coeFn_sub (-(r^2) • H1R.toL f) (mulR (Bx (clock t)) (H1R.d v)),
    Lp.coeFn_smul (-(r^2)) (H1R.toL f), Lp.coeFn_smul (a^2*r^2) (mulR (B (clock t)) (H1R.toL v)),
    mulR_ae (Bx_bdd (clock t)) (H1R.d v),mulR_ae (B_bdd (clock t)) (H1R.toL v),
    probe_val p.dd.mag.dd t,probe_dx p t,probe_val p t] with x h0 h1 h2 h3 h4 h5 h6 h7 h8
  have q : conj (w x) = r^2 * (r * force (κ S k t) φ (Real.exp (-t)*x)) := by
    unfold w
    rw [h0,Pi.add_apply,h1,Pi.sub_apply,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,h5]
    unfold v f a r
    simp only [Pi.smul_apply,smul_eq_mul,h6,h7,h8,pull,pow_one,Bx_clock ht,
      B,Comoving.r,time_clock ht,Complex.ofReal_mul,map_add,map_sub,map_neg,map_mul,map_pow,
      Complex.conj_ofReal,starRingEnd_self_apply,force_eq p]
    ring
  rw [RCLike.inner_apply,q]
  unfold r
  linear_combination H1R.toL u x * ((Real.exp (-t):ℂ)*force (κ S k t) φ (Real.exp (-t)*x)) * (exp_scale t)
end Stagnation.Wave
