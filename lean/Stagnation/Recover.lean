import Stagnation.Projection
/-! Recover the differential Cauchy problem from the physical-time tests.
When freezing a time-dependent coefficient its variation vanishes at the
base time, so continuity of the other factor suffices. -/
open Set Filter Topology Tearing
open scoped InnerProductSpace
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

private theorem vary {f u : ℝ → ℂ} {t : ℝ} {a : ℂ}
    (e : HasDerivAt f a t) (c : ContinuousAt u t) :
    HasDerivAt (fun s => (f s-f t)*u s) (a*u t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (e.tendsto_slope.mul (c.tendsto.mono_left nhdsWithin_le_nhds)).congr fun s => ?_
  simp only [slope_def_module,sub_self,zero_mul,sub_zero,Complex.real_smul,mul_assoc]

variable {t S k P : ℝ}
theorem time_pos (ht : 0 < t) : 0 < time t := by
  rw [time,max_eq_left ht.le]
  exact half_pos (Real.log_pos (by linarith))

theorem time_der (ht : 0 < t) : HasDerivAt time (1/(1+2*t)) t := by
  have u : 0 < 1+2*t := by positivity
  have d := (((((hasDerivAt_id' t).const_mul 2).const_add 1).log u.ne').div_const 2)
  refine (d.congr_of_eventuallyEq ?_).congr_deriv (by field_simp)
  filter_upwards [lt_mem_nhds ht] with v hv
  simp [time,max_eq_left (le_of_lt hv)]

theorem clock_time (ht : 0 ≤ t) : clock (time t) = t := by
  rw [clock,time,max_eq_left ht,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.exp_log (by positivity)]; ring

theorem time_exp (ht : 0 ≤ t) : Real.exp (2*time t) = 1+2*t := by
  rw [← clock_factor,clock_time ht]

variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]
variable {y : ℝ → X × Y}

theorem RealTime.induct (h : RealTime P S k y) (ht : 0 < t) (u : X) :
    HasDerivAt (fun s => ⟪val X u,val X (y (time s)).1⟫_ℂ)
      (-(⟪u,elliptic X (c S k t) (y (time t)).1⟫_ℂ) +
        coupling k t * ⟪val X u,field t (val Y (y (time t)).2)⟫_ℂ) t := by
  refine (((h.2 _ (time_pos ht)).1 u).scomp t (time_der ht)).congr_deriv ?_
  have e : r t^2 = 1/(1+2*t) := by rw [eq_div_iff (by positivity),mul_comm,dilation_rate ht.le]
  rw [fluxRate,lapPair,clock_time ht.le,time_exp ht.le,Complex.real_smul,coupling,e,K,r]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one]
  have a : ((1+2*t:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1+2*t).ne'
  field_simp <;> ring

theorem half_preimage {b : ℝ} {v w : Y} (a : mass Y w = elliptic Y b v) :
    ∃ z : Y, mass Y z = v ∧ halfDual b z = w := by
  let z := w - ((b:ℂ)-1) • v
  have e : mass Y z = v := by
    apply ext_inner_left ℂ
    intro u
    unfold z
    rw [map_sub,map_smul,a,inner_sub_right,inner_smul_right,ell_decomp]; ring
  refine ⟨z,e,?_⟩
  rw [halfDual,e]
  exact sub_add_cancel _ _

theorem RealTime.vort (h : RealTime P S k y) (ht : 0 < t)
    {v w : Y} (e : mass Y w = elliptic Y (c S k t) v) :
    HasDerivAt (Comoving.vort S k v (fun s => (y (time s)).2))
      (-((1+2*t:ℝ):ℂ) * P * ⟪w,elliptic Y (c S k t) (y (time t)).2⟫_ℂ -
        (k:ℂ)*r t*⟪v,Comoving.force X Y S k t (y (time t)).1⟫_ℂ) t := by
  obtain ⟨z,hz,hw⟩ := half_preimage e
  have a := ((h.2 _ (time_pos ht)).2 z).scomp t (time_der ht)
  refine (a.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    have p := (mem_Ioi.mp hs).le
    simp only [Function.comp_apply,Comoving.vort,lapPair,time_exp p,clock_time p,hz]
  rw [vortRate,lapPair,hz,clock_time ht.le,hw,time_exp ht.le,Complex.real_smul,K,r,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul]
  have u : ((1+2*t:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1+2*t).ne'
  field_simp

set_option maxHeartbeats 600000 in
theorem RealTime.momentum (h : RealTime P S k y) (ht : 0 < t) (v w : Y)
    (e : mass Y w = elliptic Y (c S k t) v) :
    HasDerivAt (fun s => ⟪v,elliptic Y (c S k t) (y (time s)).2⟫_ℂ)
      (vorticityRHS P S k t (y (time t)).1 (y (time t)).2 v w) t := by
  let A := fun s : ℝ => ((1+2*s:ℝ):ℂ)
  let b := fun s => (c S k s:ℂ)
  let g := fun s => (y (time s)).2
  let m := fun s => ⟪v,mass Y (g s)⟫_ℂ
  let q := fun s => ⟪v,elliptic Y (c S k s) (g s)⟫_ℂ
  have a0 : 0 < 1+2*t := by positivity
  have ap : A t ≠ 0 := Complex.ofReal_ne_zero.mpr a0.ne'
  have da : HasDerivAt A 2 t :=
    ((((hasDerivAt_id' t).const_mul 2).const_add 1).ofReal_comp).congr_deriv (by push_cast; ring)
  have db := (c_deriv S k ht).ofReal_comp
  have cg : ContinuousAt g t :=
    (h.1.snd.continuousAt (Ici_mem_nhds (time_pos ht))).comp (f := time) time_cont.continuousAt
  have cm : ContinuousAt m t :=
    continuousAt_const.inner ((mass Y).continuous.continuousAt.comp cg)
  have cq : ContinuousAt q t := by
    have ce : Continuous (elliptic Y) := by unfold elliptic; fun_prop
    exact continuousAt_const.inner (((ce.comp (c_cont S k)).continuousAt).clm_apply cg)
  have u := ((h.vort ht e).fun_sub (vary da cq)).fun_sub ((vary db cm).const_mul (A t))
  refine (u.const_mul (A t)⁻¹).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · refine Eventually.of_forall fun s => ?_
    change _ = (A t)⁻¹ * ((A s*q s - (A s-A t)*q s) - A t*((b s-b t)*m s))
    rw [← div_eq_inv_mul,eq_div_iff ap]
    unfold q m g b
    simp only [ell_decomp]
    ring
  have rr : (r t:ℂ)^2 = 1 / A t := by
    rw [eq_div_iff ap,mul_comm]; unfold A; exact_mod_cast dilation_rate ht.le
  change (A t)⁻¹ * ((-(A t)*(P:ℂ)*_ - _ - 2*q t) - A t*((((-4*c S k t/(1+2*t):ℝ):ℂ))*m t)) = _
  rw [Complex.ofReal_div]
  unfold vorticityRHS coupling
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_mul,rr]
  unfold q m g A
  unfold A at ap; push_cast at ap ⊢
  field_simp <;> ring

theorem RealTime.recover (h : RealTime P S k y) :
    Tested P S k (y 0) (fun s => y (time s)) := by
  refine ⟨by simp [time],h.1.comp time_cont.continuousOn ?_,fun t ht =>
    ⟨h.induct ht,h.momentum ht⟩⟩
  intro s hs
  rcases (mem_Ici.mp hs).eq_or_lt with rfl|p
  · simp [time]
  exact (time_pos p).le
end Stagnation.Wave
