import Stagnation.HeatCore
import Stagnation.Dilation

/-! Bounded part of the actual half-line wave equations.

ξ = e^t x, τ = (e^(2t)-1)/2. After division by e^(2t) the elliptic
operator is -∂ξ² + c with c = (κ(t)e^(-t))². In the force we use
FM a = (F' a - F a')' + c F a, with derivatives in ξ. This avoids
an unbounded differentiation of the flux in the perturbation. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Comoving

def clock (t : ℝ) := (Real.exp (2*t)-1)/2
def time (s : ℝ) := Real.log (1 + 2*max s 0) / 2
def r (s : ℝ) := Real.exp (-time s)
def c (S k s : ℝ) := (δ S * k * r s^2)^2

theorem clock_pos {t : ℝ} (h : 0 < t) : 0 < clock t :=
  half_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

theorem time_clock {t : ℝ} (h : 0 ≤ t) : time (clock t) = t := by
  have a : 0 ≤ clock t := by
    unfold clock; exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by norm_num)
  rw [time,max_eq_left a, clock,show 1 + 2*((Real.exp (2*t)-1)/2) = Real.exp (2*t) by ring,
    Real.log_exp]; ring

theorem clock_deriv (t : ℝ) : HasDerivAt clock (Real.exp (2*t)) t :=
  (((((hasDerivAt_id' t).const_mul 2).exp).sub_const 1).div_const 2).congr_deriv (by ring)

theorem c_eq (S k : ℝ) {t : ℝ} (h : 0 ≤ t) :
    c S k (clock t) = (Wave.κ S k t * Real.exp (-t))^2 := by
  rw [c,r,time_clock h,Wave.κ,Wave.K]; ring

@[fun_prop] theorem time_cont : Continuous time := by
  have h : ∀ x : ℝ, 1 + 2*max x 0 ≠ 0 := fun x => by
    have := le_max_right x 0; linarith
  unfold time; fun_prop (disch := exact h _)
@[fun_prop] theorem r_cont : Continuous r := Real.continuous_exp.comp time_cont.neg
@[fun_prop] theorem c_cont (S k : ℝ) : Continuous (c S k) := by unfold c; fun_prop
theorem r_pos (s : ℝ) : 0 < r s := Real.exp_pos _
theorem c_pos {S k : ℝ} (hs : 0 < S) (hk : 0 < k) (s : ℝ) : 0 < c S k s := by
  have := r_pos s
  unfold c δ; positivity

def field (s : ℝ) := (β:ℂ) • mulL (scaled G (time s))
def slope (s : ℝ) := ((β*r s : ℝ):ℂ) • mulL (scaled (deriv G) (time s))
@[fun_prop] theorem field_time_cont : Continuous field :=
  (continuous_const (y := (β:ℂ))).smul (field_cont.comp time_cont)
@[fun_prop] theorem slope_time_cont : Continuous slope :=
  (Complex.continuous_ofReal.comp (continuous_const.mul r_cont)).smul (slope_cont.comp time_cont)

theorem field_value (s : ℝ) (v : L2) :
    ∀ᵐ x ∂μp, field s v x = F (r s*x) * v x := by
  have e := scaled_bdd bddG G_cont (time s)
  rw [field,smul_apply]
  filter_upwards [Lp.coeFn_smul (β:ℂ) (mulL _ v),mulL_ae e v] with x a b
  rw [a,Pi.smul_apply,smul_eq_mul,b,F,r,scaled,Complex.ofReal_mul,mul_assoc]

theorem slope_value (s : ℝ) (v : L2) :
    ∀ᵐ x ∂μp, slope s v x = Complex.ofReal (deriv (fun y => F (r s*y)) x) * v x := by
  have e := scaled_bdd bddG' dG_cont (time s)
  rw [slope,smul_apply]
  filter_upwards [Lp.coeFn_smul ((β*r s : ℝ):ℂ) (mulL _ v),mulL_ae e v] with x a b
  have d : HasDerivAt (fun y => F (r s*y)) (β * deriv G (r s*x) * r s) x := by
    have h := (F_deriv (r s*x)).comp x ((hasDerivAt_id' x).const_mul (r s))
    refine h.congr_deriv ?_
    rw [dG_eq,F]; ring
  rw [a,Pi.smul_apply,smul_eq_mul,b,d.deriv,scaled,r]
  push_cast; ring

variable (X Y : Submodule ℂ H1) [CompleteSpace X] [CompleteSpace Y]

/-- Multiplication by F in the H¹ inner product, with target parity X. -/
def flux (s : ℝ) : Y →L[ℂ] X :=
  (val X).adjoint.comp ((field s).comp (val Y)) +
  (dx X).adjoint.comp ((field s).comp (dx Y) + (slope s).comp (val Y))

/-- The functional v ↦ Q(a,Fv), represented using the fixed H¹ metric. -/
def force (S k s : ℝ) : X →L[ℂ] Y :=
  (dx Y).adjoint.comp ((field s).comp (dx X) - (slope s).comp (val X)) +
    (c S k s:ℂ) • (val Y).adjoint.comp ((field s).comp (val X))

theorem force_form (S k s : ℝ) (a : X) (v : Y) :
    ⟪v,force X Y S k s a⟫_ℂ =
    ⟪dx Y v, field s (dx X a) - slope s (val X a)⟫_ℂ +
    (c S k s:ℂ)*⟪val Y v, field s (val X a)⟫_ℂ := by
  simp only [force,add_apply,smul_apply,sub_apply,ContinuousLinearMap.comp_apply,
    inner_add_right,inner_smul_right,ContinuousLinearMap.adjoint_inner_right]

theorem flux_form (s : ℝ) (g : Y) (a : X) :
    ⟪a,flux X Y s g⟫_ℂ =
    ⟪val X a,field s (val Y g)⟫_ℂ +
    ⟪dx X a,field s (dx Y g) + slope s (val Y g)⟫_ℂ := by
  simp only [flux,add_apply,ContinuousLinearMap.comp_apply,
    inner_add_right,ContinuousLinearMap.adjoint_inner_right]

@[fun_prop] theorem flux_cont : Continuous (flux X Y) := by
  unfold flux
  exact (continuous_const.clm_comp (field_time_cont.clm_comp continuous_const)).add
    (continuous_const.clm_comp ((field_time_cont.clm_comp continuous_const).add
      (slope_time_cont.clm_comp continuous_const)))

@[fun_prop] theorem force_cont (S k : ℝ) : Continuous (force X Y S k) := by
  unfold force
  exact (continuous_const.clm_comp ((field_time_cont.clm_comp continuous_const).sub
    (slope_time_cont.clm_comp continuous_const))).add
    ((Complex.continuous_ofReal.comp (c_cont S k)).smul
      (continuous_const.clm_comp (field_time_cont.clm_comp continuous_const)))

def aPart (S k s : ℝ) : X × Y →L[ℂ] X :=
  ((1 - c S k s : ℝ):ℂ) • ContinuousLinearMap.fst ℂ X Y +
  ((r s^2 * (k*r s):ℝ):ℂ) • (flux X Y s).comp (ContinuousLinearMap.snd ℂ X Y)

def gPart (P S k s : ℝ) : X × Y →L[ℂ] Y :=
  ((P*(1 - c S k s) - 2*r s^2:ℝ):ℂ) • ContinuousLinearMap.snd ℂ X Y +
  (inverse Y (c S k s)).comp (
    ((4*r s^2*c S k s:ℝ):ℂ) • (mass Y).comp (ContinuousLinearMap.snd ℂ X Y) -
    ((r s^2 * (k*r s):ℝ):ℂ) • (force X Y S k s).comp (ContinuousLinearMap.fst ℂ X Y))

def perturb (P S k s : ℝ) := (aPart X Y S k s).prod (gPart X Y P S k s)

theorem perturb_cont (P : ℝ) {S k : ℝ} (hS : 0 < S) (hk : 0 < k) :
    Continuous (perturb X Y P S k) := by
  have inv : Continuous (fun s => inverse Y (c S k s)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (inverse_cont Y (c_pos hS hk s)).comp (f := c S k) (c_cont S k).continuousAt
  have a : Continuous (aPart X Y S k) := by
    have z : Continuous (fun s => ((r s^2 * (k*r s):ℝ):ℂ)) := by fun_prop
    unfold aPart
    exact Continuous.add (by fun_prop) (z.smul
      ((flux_cont X Y).clm_comp continuous_const))
  have b : Continuous (gPart X Y P S k) := by
    have z : Continuous (fun s => ((r s^2 * (k*r s):ℝ):ℂ)) := by fun_prop
    unfold gPart
    exact Continuous.add (by fun_prop) (inv.clm_comp (Continuous.sub (by fun_prop)
      (z.smul ((force_cont X Y S k).clm_comp continuous_const))))
  exact (ContinuousLinearMap.prodL ℂ).continuous.comp (a.prodMk b)

end Stagnation.Comoving
