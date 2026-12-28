import MathlibImports
import Stagnation.Vorticity

/-! Physical time in the transported spatial coordinate. The two identities
include the right derivative at the initial time. -/
open Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Comoving
variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]
variable {P S k t : ℝ} {z : X × Y} {y : ℝ → X × Y}

theorem extend_right {a b : ℝ → ℂ} (ca : ContinuousOn a (Ici 0))
    (cb : ContinuousOn b (Ici 0)) (h : ∀ t > 0, HasDerivAt a (b t) t) (ht : 0 ≤ t) :
    HasDerivWithinAt a (b t) (Ici 0) t := by
  rcases ht.eq_or_lt with rfl|ht
  · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
      ((ca _ (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    refine (cb _ (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self) |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (h s hs).deriv.symm
  exact (h _ ht).hasDerivWithinAt

theorem clock_cont : Continuous clock := by unfold clock; fun_prop

theorem clock_maps : MapsTo clock (Ici 0) (Ici 0) := by
  intro t ht
  have h : 0 ≤ t := ht
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by norm_num)

theorem clock_factor (t : ℝ) : 1+2*clock t = Real.exp (2*t) := by unfold clock; ring

theorem clock_coupling (k : ℝ) (ht : 0 ≤ t) :
    Real.exp (2*t) * coupling k (clock t) = Wave.K k t := by
  rw [coupling,← mul_assoc,← clock_factor,dilation_rate (clock_maps ht),one_mul,
    r,time_clock ht]; rfl

theorem clock_wave (k : ℝ) (ht : 0 ≤ t) : k * r (clock t) = Wave.K k t := by
  rw [r,time_clock ht]; rfl

def lapPair (S k t : ℝ) (v u : X) :=
  (Real.exp (2*t):ℂ) * ⟪v,elliptic X (c S k (clock t)) u⟫_ℂ

def fluxRate (S k t : ℝ) (u : X × Y) (φ : X) :=
  -lapPair S k t φ u.1 + Wave.K k t * ⟪val X φ,field (clock t) (val Y u.2)⟫_ℂ

def vortRate (P S k t : ℝ) (u : X × Y) (φ ψ : Y) :=
  -(P:ℂ)*Real.exp (2*t)*lapPair S k t ψ u.2 -
    (Wave.K k t:ℂ)*Real.exp (2*t)*⟪φ, force X Y S k (clock t) u.1⟫_ℂ

theorem lapPair_cont {u v : ℝ → X} (S k : ℝ) (a : ContinuousOn u (Ici 0))
    (b : ContinuousOn v (Ici 0)) :
    ContinuousOn (fun t => lapPair S k t (u t) (v t)) (Ici 0) := by
  have c1 := (c_cont S k).comp clock_cont
  have c2 : Continuous (fun t => elliptic X (c S k (clock t))) :=
    (show Continuous (elliptic X) by unfold elliptic; fun_prop).comp c1
  exact ContinuousOn.mul (by fun_prop) (a.inner (c2.continuousOn.clm_apply b))

theorem fluxRate_cont (S k : ℝ) (φ : X) (hy : ContinuousOn y (Ici 0)) :
    ContinuousOn (fun t => fluxRate S k t (y t) φ) (Ici 0) := by
  have c1 := (field_time_cont.comp clock_cont).continuousOn.clm_apply
    ((val Y).continuous.comp_continuousOn hy.snd)
  have k1 : Continuous (fun t => (Wave.K k t:ℂ)) := by unfold Wave.K; fun_prop
  exact (lapPair_cont S k continuousOn_const hy.fst).neg.add
    (k1.continuousOn.mul (continuousOn_const.inner c1))

theorem vortRate_cont (P S k : ℝ) (φ : Y) {ψ : ℝ → Y} (cψ : Continuous ψ)
    (hy : ContinuousOn y (Ici 0)) :
    ContinuousOn (fun t => vortRate P S k t (y t) φ (ψ t)) (Ici 0) := by
  have c1 := ((force_cont X Y S k).comp clock_cont).continuousOn.clm_apply hy.fst
  have k1 : Continuous (fun t => (Wave.K k t:ℂ)*Real.exp (2*t)) := by unfold Wave.K; fun_prop
  exact ((show Continuous (fun t => -(P:ℂ)*Real.exp (2*t)) by fun_prop).continuousOn.mul (lapPair_cont S k cψ.continuousOn hy.snd)).sub
    (k1.continuousOn.mul (continuousOn_const.inner c1))

theorem physical_flux (hX : H10 ≤ X) (hs : 0 < S) (hk : 0 < k)
    (d : Differential X Y P S k z y) (φ : X) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ⟪val X φ,val X (y (clock s)).1⟫_ℂ)
      (fluxRate S k t (y (clock t)) φ) (Ici 0) t := by
  have cy := d.2.1.comp clock_cont.continuousOn clock_maps
  have ca : ContinuousOn (fun s => ⟪val X φ,val X (y (clock s)).1⟫_ℂ) (Ici 0) :=
    continuousOn_const.inner ((val X).continuous.comp_continuousOn cy.fst)
  refine extend_right ca (fluxRate_cont S k φ cy) (fun s h => ?_) ht
  have a := ((tested_iff hX hs hk).mpr d).2.2 _ (clock_pos h) |>.1 φ
  refine (a.scomp s (clock_deriv s)).congr_deriv ?_
  simp only [fluxRate,lapPair,Function.comp_apply,Complex.real_smul]
  rw [← clock_coupling k h.le,Complex.ofReal_mul]; ring

theorem physical_vorticity (hs : 0 < S) (hk : 0 < k)
    (d : Differential X Y P S k z y) (φ : Y) {ψ : ℝ → Y}
    (cψ : Continuous ψ) (e : ∀ t ≥ 0, mass Y (ψ t) = elliptic Y (c S k (clock t)) φ)
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => lapPair S k s φ (y (clock s)).2)
      (vortRate P S k t (y (clock t)) φ (ψ t)) (Ici 0) t := by
  have cy := d.2.1.comp clock_cont.continuousOn clock_maps
  have ca := lapPair_cont S k (continuousOn_const (c := φ)) cy.snd
  refine extend_right ca (vortRate_cont P S k φ cψ cy) (fun s h => ?_) ht
  have a := vort_deriv hs hk d (clock_pos h) φ (ψ s) (e s h.le)
  refine ((a.scomp s (clock_deriv s)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · refine Eventually.of_forall fun x => ?_
    simp only [lapPair,vort,Function.comp_apply,clock_factor]
  simp only [vortRate,lapPair,Function.comp_apply,clock_factor,Complex.real_smul]
  rw [← clock_wave k h.le,Complex.ofReal_mul]; ring

end Stagnation.Comoving
