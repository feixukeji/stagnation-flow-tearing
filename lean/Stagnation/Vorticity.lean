import Stagnation.Material

/-! Equivalent weak formulation in transported coordinates, including
the derivative of the time-dependent Laplacian. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Comoving

variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]
variable {P S k t : ℝ} {z : X × Y} {y : ℝ → X × Y}

set_option maxHeartbeats 600000 in
theorem tested_iff (hX : H10 ≤ X) (hs : 0 < S) (hk : 0 < k) :
    Tested P S k z y ↔ Differential X Y P S k z y := by
  unfold Tested Differential
  refine and_congr_right fun e0 => and_congr_right fun cy => ?_
  constructor
  · intro h t ht
    have f := (perturb_cont X Y P hs hk).continuousOn.clm_apply cy
    constructor
    · have ca : ContinuousOn (fun t => mass X (aPart X Y S k t (y t)) - (y t).1) (Ici 0) :=
        ((mass X).continuous.comp_continuousOn f.fst).sub cy.fst
      refine of_test_inner ((mass X).continuous.comp_continuousOn cy.fst) ca (fun s h' u => ?_) ht
      simp only [Function.comp_apply, mass_form _ (y _).1,flux_rhs hX]
      exact (h s h').1 u
    have cg : ContinuousOn (fun t => mass Y (gPart X Y P S k t (y t)) - P • (y t).2) (Ici 0) :=
      ((mass Y).continuous.comp_continuousOn f.snd).sub ((continuous_const (y := P)).continuousOn.smul cy.snd)
    refine of_test_inner ((mass Y).continuous.comp_continuousOn cy.snd) cg (fun s h' w => ?_) ht
    let v := inverse Y (c S k s) (mass Y w)
    have a : mass Y w = elliptic Y (c S k s) v := (inverse_eq Y (c_pos hs hk s) (mass Y w)).symm
    simp only [Function.comp_apply,test_ell a,momentum_rhs hs hk P s (y s).1 (y s).2 a]
    exact (h s h').2 v w a
  intro h t ht
  constructor
  · intro v
    have d := test_inner (h t ht).1 v
    rw [flux_rhs hX S k t (y t).1 (y t).2 v] at d
    simp only [mass_form] at d
    exact d
  intro v w a
  have d := test_inner (h t ht).2 w
  rw [momentum_rhs hs hk P t (y t).1 (y t).2 a] at d
  simp only [test_ell a] at d
  exact d

theorem tested_wellposed (hX : H10 ≤ X) (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) :
    ∃ E : ℝ → (X × Y) →L[ℂ] (X × Y),
      (∀ z, Tested P S k z (fun t => E t z)) ∧
      (∀ z y, Tested P S k z y → ∀ t ≥ 0, y t = E t z) ∧
      ∀ T ≥ 0, BddAbove ((fun t => ‖E t‖) '' Icc 0 T) := by
  obtain ⟨E,a,b,d⟩ := wellposed X Y hp hs hk
  exact ⟨E,fun u => (tested_iff hX hs hk).mpr (a u),
    fun u v e => b u v ((tested_iff hX hs hk).mp e),d⟩

theorem dilation_rate (ht : 0 ≤ t) : (1+2*t)*r t^2 = 1 := by
  have a : 0 < 1+2*t := by linarith
  rw [r,time,max_eq_left ht,← Real.exp_nat_mul]
  rw [show ((2:ℕ):ℝ)* -(Real.log (1+2*t)/2) = -Real.log (1+2*t) by push_cast; ring,
    Real.exp_neg,Real.exp_log a,mul_inv_cancel₀ a.ne']

theorem c_deriv (S k : ℝ) (ht : 0 < t) :
    HasDerivAt (c S k) (-4 * c S k t / (1+2*t)) t := by
  have eq : c S k =ᶠ[𝓝 t] (fun s => (δ S*k/(1+2*s))^2) := by
    filter_upwards [Ioi_mem_nhds ht] with s h
    have a : 0 ≤ s := (mem_Ioi.mp h).le
    have e : r s^2 = (1+2*s)⁻¹ :=
      by rw [← one_div,eq_div_iff (by linarith),mul_comm]; exact dilation_rate a
    rw [c,e,div_eq_mul_inv]
  have u : 0 < 1+2*t := by linarith
  have d : HasDerivAt (fun s : ℝ => 1+2*s) 2 t :=
    (((hasDerivAt_id' t).const_mul 2).const_add 1).congr_deriv (by ring)
  refine ((((hasDerivAt_const t (δ S*k)).div d u.ne').pow 2).congr_of_eventuallyEq eq).congr_deriv ?_
  rw [eq.eq_of_nhds]
  simp only [Pi.div_apply,Pi.pow_apply]
  field_simp; ring_nf
  have l : 0 < 1+t*2 := by linarith
  field_simp; ring

/-- Test Lg in the ξ coordinate. The time-dependent factor is e^(2t_phys).
The force and viscous terms are divided by dτ/dt_phys = e^(2t_phys). -/
def vort (S k : ℝ) (γ : Y) (g : ℝ → Y) (u : ℝ) : ℂ :=
  ((1+2*u:ℝ):ℂ) * ⟪γ,elliptic Y (c S k u) (g u)⟫_ℂ

theorem vort_deriv (hs : 0 < S) (hk : 0 < k)
    (h : Differential X Y P S k z y) (ht : 0 < t) (v w : Y)
    (a : mass Y w = elliptic Y (c S k t) v) :
    HasDerivAt (vort S k v (fun s => (y s).2))
      (-((1+2*t:ℝ):ℂ) * P * ⟪w,elliptic Y (c S k t) (y t).2⟫_ℂ -
        (k:ℂ) * r t * ⟪v,force X Y S k t (y t).1⟫_ℂ) t := by
  have d := test_inner (h.2.2 t ht).2 w
  rw [momentum_rhs hs hk P t (y t).1 (y t).2 a] at d
  simp only [test_ell a] at d
  have dv := test_inner (h.2.2 t ht).2 v
  have da : HasDerivAt (fun s : ℝ => ((1+2*s:ℝ):ℂ)) 2 t :=
    ((((hasDerivAt_id' t).const_mul 2).const_add 1).ofReal_comp).congr_deriv (by push_cast; ring)
  have dc := ((c_deriv S k ht).ofReal_comp.sub_const (c S k t:ℂ))
  have du := da.fun_mul (d.fun_add (dc.fun_mul dv))
  refine (du.congr_of_eventuallyEq ?_).congr_deriv ?_
  · refine Eventually.of_forall fun u => ?_
    simp only [vort,ell_decomp, Pi.sub_apply]
    ring
  have u : 0 < 1+2*t := by linarith
  have du' : ((1+2*t:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u.ne'
  have e : ((1+2*t:ℝ):ℂ) * (r t:ℂ)^2 = 1 := by exact_mod_cast dilation_rate ht.le
  have m : ((1+2*t:ℝ):ℂ)*(((-4*c S k t/(1+2*t):ℝ):ℂ)) = -4 * (c S k t:ℂ) := by
    rw [Complex.ofReal_div,mul_div_cancel₀ _ du']; push_cast; ring
  simp only [vorticityRHS,coupling,sub_self,zero_mul,add_zero,
    Complex.ofReal_mul,Complex.ofReal_pow]
  linear_combination
    (-2*⟪v,elliptic Y (c S k t) (y t).2⟫_ℂ +
     4*(c S k t:ℂ)*⟪v,mass Y (y t).2⟫_ℂ -
     (k:ℂ)*r t*⟪v,force X Y S k t (y t).1⟫_ℂ) * e +
    ⟪v,mass Y (y t).2⟫_ℂ * m
end Stagnation.Comoving
