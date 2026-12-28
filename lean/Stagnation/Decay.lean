import Stagnation.Profile
import Tearing.Outer

/-! Global rational barriers for Dawson's integral and its first derivative.
The bounds here work at both ends, in particular x |G'| ≤ 10 G. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation

theorem dG_eq (x : ℝ) : deriv G x = 1-x*G x := (G_deriv x).deriv
theorem dG_cont : Continuous (deriv G) :=
  continuous_iff_continuousAt.2 fun _ => (G_second _).continuousAt

theorem ddG_eq (x : ℝ) : deriv (deriv G) x = -G x - x*deriv G x := (G_second x).deriv
theorem ddG_cont : Continuous (deriv (deriv G)) := by
  rw [show deriv (deriv G) = _ from funext ddG_eq]
  exact G_cont.neg.sub (continuous_id.mul dG_cont)

theorem comparison_G {v w : ℝ → ℝ} (h : ∀ x : ℝ, HasDerivAt v (w x) x)
    (z : v 0 = 0) (b : ∀ x ≥ 0, 0 ≤ w x + x*v x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ v x := by
  let f := fun t => Real.exp (t^2/2)*v t
  have d : ∀ t, HasDerivAt f (Real.exp (t^2/2)*(w t + t*v t)) t := by
    intro t
    exact ((((hd_sq t).div_const 2).exp).fun_mul (h t)).congr_deriv (by ring)
  have m : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(d t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (b t (interior_subset ht))
  have e := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [f,z,mul_zero] at e
  exact nonneg_of_mul_nonneg_right e (Real.exp_pos _)

private def barrier (c x : ℝ) := x/(x^2+2) + c*x/(x^2+2)^2

private theorem barrier_d (c x : ℝ) :
    HasDerivAt (barrier c)
      (1 - x*barrier c x +
        (c*(x^4-x^2+2)-(2+3*x^2)*(x^2+2))/(x^2+2)^3) x := by
  have d := (hd_sq x).add_const 2
  have h : x^2+2 ≠ 0 := by positivity
  refine (((hasDerivAt_id' x).div d h).fun_add
    (((hasDerivAt_id' x).const_mul c).div (d.pow 2) (pow_ne_zero 2 h))).congr_deriv ?_
  unfold barrier
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem G_lower {x : ℝ} (hx : 0 ≤ x) : x ≤ (x^2+2)*G x := by
  have c := comparison_G (fun t => (G_deriv t).fun_sub (barrier_d 0 t))
    (by simp [barrier]) (by
      intro t _
      simp only [zero_mul,zero_sub,neg_div]
      linarith [show 0 ≤ (2+3*t^2)*(t^2+2)/(t^2+2)^3 by positivity]) hx
  have e := sub_nonneg.mp c
  simp only [barrier,zero_mul,zero_div,add_zero] at e
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp e

theorem G_upper {x : ℝ} (hx : 0 ≤ x) : (x^2+2)^2*G x ≤ x*(x^2+14) := by
  have c := comparison_G (fun t => (barrier_d 12 t).fun_sub (G_deriv t))
    (by simp [barrier]) (by
      intro t _
      have s : 0 ≤ 12*(t^4-t^2+2)-(2+3*t^2)*(t^2+2) := by
        nlinarith [sq_nonneg (3*t^2-10/3)]
      linarith [div_nonneg s (show 0 ≤ (t^2+2)^3 by positivity)]) hx
  have e := sub_nonneg.mp c
  unfold barrier at e
  field_simp at e
  linarith

theorem dG_bound {x : ℝ} (hx : 0 ≤ x) : (x^2+2)*|deriv G x| ≤ 10 := by
  have g := mul_le_mul_of_nonneg_left (G_lower hx) hx
  have k := mul_le_mul_of_nonneg_left (G_upper hx) hx
  rw [← abs_of_pos (by positivity : 0 < x^2+2),← abs_mul,abs_le,dG_eq]
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < x^2+2)
    linarith [sq_nonneg x]
  linarith

theorem dG_weight {x : ℝ} (hx : 0 ≤ x) : x*|deriv G x| ≤ 10*G x := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < x^2+2)
  linarith [mul_le_mul_of_nonneg_left (dG_bound hx) hx, G_lower hx]

theorem mem_G : MemLp (fun x => (G x : ℂ)) 2 μp :=
  memLp_of_bound G_cont fun _ h => G_bound h

theorem mem_dG : MemLp (fun x => Complex.ofReal (deriv G x)) 2 μp := by
  refine memLp_of_bound dG_cont (K := 10) fun x h => le_trans ?_ (dG_bound h)
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (x-1)]) (abs_nonneg _)

theorem ddG_le {x : ℝ} (hx : 0 < x) : |deriv (deriv G) x| ≤ 11 * G x := by
  rw [ddG_eq]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_of_pos (G_pos hx),abs_mul,abs_of_pos hx]
  linarith [dG_weight hx.le]

theorem mem_ddG : MemLp (fun x => Complex.ofReal (deriv (deriv G) x)) 2 μp := by
  refine memLp_of_bound ddG_cont (K := 44) fun x h => ?_
  rcases h.eq_or_lt with rfl|h
  · simp [ddG_eq]
  have a := G_bound h.le
  rw [abs_of_pos (G_pos h)] at a
  linarith [mul_le_mul_of_nonneg_left (ddG_le h) (by linarith : 0 ≤ 1+x)]

/-- Logarithmic derivative on (0,∞). -/
def logD (x : ℝ) := deriv G x / G x
def V (x : ℝ) := if x = 0 then 2 else 1 + x * logD x

theorem logD_bound {x : ℝ} (hx : 0 < x) : |logD x| ≤ 10 / x := by
  rw [logD,abs_div,abs_of_pos (G_pos hx), div_le_div_iff₀ (G_pos hx) hx,mul_comm]
  exact dG_weight hx.le

theorem V_mul (x : ℝ) (hx : 0 < x) : deriv (deriv G) x = -(V x * G x) := by
  rw [V,if_neg hx.ne',logD,ddG_eq]
  have := G_pos hx
  field_simp; ring

theorem V_cont_pos : ContinuousOn V (Ioi 0) := by
  refine ContinuousOn.congr (f := fun x => 1 + x * logD x) ?_
    (fun x hx => if_neg (ne_of_gt hx))
  exact continuousOn_const.add (continuousOn_id.mul (dG_cont.continuousOn.div G_cont.continuousOn
    (fun _ hx => (G_pos hx).ne')))

theorem bddV : BddM V := by
  refine ⟨V_cont_pos.aestronglyMeasurable measurableSet_Ioi,11,fun x hx => ?_⟩
  have e := ddG_le hx
  rw [V_mul x hx,abs_neg,abs_mul,abs_of_pos (G_pos hx)] at e
  exact le_of_mul_le_mul_right e (G_pos hx)

theorem logD_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt logD (-V x - logD x^2) x := by
  have hp := G_pos hx
  have d : HasDerivAt G (deriv G x) x := by rw [dG_eq]; exact G_deriv x
  have d' : HasDerivAt (deriv G) (-(V x * G x)) x := by
    rw [← V_mul _ hx,ddG_eq]; exact G_second x
  refine (d'.div d hp.ne').congr_deriv ?_
  unfold logD; field_simp

end Stagnation
