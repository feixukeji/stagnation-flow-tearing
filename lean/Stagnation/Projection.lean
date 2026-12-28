import Stagnation.AllTests

/-! An arbitrary Eulerian solution satisfies both half-line test systems
in the physical time variable. -/
open Set Filter Topology MeasureTheory Tearing
open scoped InnerProductSpace
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]

def halfDual (b : ℝ) (w : Y) : Y := w + ((b:ℂ)-1) • mass Y w

def RealTime (P S k : ℝ) (y : ℝ → X × Y) : Prop :=
  ContinuousOn y (Ici 0) ∧ ∀ t > 0,
    (∀ u : X, HasDerivAt (fun s => ⟪val X u,val X (y s).1⟫_ℂ) (fluxRate S k t (y t) u) t) ∧
    (∀ w : Y, HasDerivAt (fun s => lapPair S k s (mass Y w) (y s).2)
      (vortRate P S k t (y t) (mass Y w) (halfDual (c S k (clock t)) w)) t)

theorem flux_split (S k t : ℝ) (y : H1R × H1R) (w : H1R) :
    rhsA S k t y w = 2*(fluxRate S k t (firstBlock y) (ev w) +
      fluxRate S k t (secondBlock y) (od w)) := by
  simp only [rhsA,lap_split,mag_split,fluxRate,firstBlock,secondBlock]
  ring

theorem dual_split (b : ℝ) (w : H1R) :
    ev (refDual b w) = halfDual b (ev w) ∧ od (refDual b w) = halfDual b (od w) := by
  have h : halves (refTest w) = (mass Even (ev w),mass H10 (od w)) :=
    Prod.ext (ev_ref w) (od_ref w)
  simp only [ev,od,refDual,map_add,map_smul,h,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,halfDual,true_and]

theorem vort_split (P S k t : ℝ) (y : H1R × H1R) (w : H1R) :
    rhsG P S k t y (refTest w) (refDual (c S k (clock t)) w) =
      2*(vortRate P S k t (firstBlock y) (mass H10 (od w)) (halfDual (c S k (clock t)) (od w)) +
        vortRate P S k t (secondBlock y) (mass Even (ev w)) (halfDual (c S k (clock t)) (ev w))) := by
  rw [rhsG,lap_split,stress_split,(dual_split _ _).1,(dual_split _ _).2,ev_ref,od_ref]
  simp only [firstBlock,secondBlock,vortRate]
  ring

theorem cancel_two {a : ℂ} {t : ℝ} {f : ℝ → ℂ}
    (h : HasDerivAt (fun s => 2*f s) (2*a) t) : HasDerivAt f a t := by
  have e : (fun s => (2:ℂ)⁻¹ * (2*f s)) = f := funext fun s => by ring
  have k := h.const_mul ((2:ℂ)⁻¹)
  rw [e,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)] at k
  exact k

@[simp] theorem lapPair_zero (S k t : ℝ) (u : X) : lapPair S k t 0 u = 0 := by simp [lapPair]

@[simp] theorem fluxRate_zero (S k t : ℝ) (u : X × Y) : fluxRate S k t u 0 = 0 := by simp [fluxRate]

@[simp] theorem vortRate_zero (P S k t : ℝ) (u : X × Y) : vortRate P S k t u 0 0 = 0 := by
  simp [vortRate]

theorem halfDual_zero (b : ℝ) : halfDual b (0:Y) = 0 := by simp [halfDual]

theorem ev_symm (x : Even) (y : H10) : ev (parity.symm (x,y)) = x :=
  congrArg Prod.fst (parity.apply_symm_apply _)
theorem od_symm (x : Even) (y : H10) : od (parity.symm (x,y)) = y :=
  congrArg Prod.snd (parity.apply_symm_apply _)

variable {P S k : ℝ} {v : Initial S k} {U : ℝ → State} {y : ℝ → H1R × H1R}
variable {hs : 0 < S} {hk : 0 < k}

theorem first_time (h : Solves P S k v U) (e : Spatial S k U y hs hk) :
    RealTime P S k (fun t => firstBlock (y t)) := by
  have cy := blockPair.continuous.comp_continuousOn e.1
  refine ⟨cy.fst,fun t ht => ⟨fun u => ?_,fun w => ?_⟩⟩
  · have d := all_flux h e (parity.symm (u,0)) ht
    simp only [mass_split,ev_symm,od_symm,map_zero,inner_zero_left,add_zero,
      flux_split,fluxRate_zero] at d
    exact cancel_two d
  have d := all_momentum h e (parity.symm (0,w)) ht
  simp only [lap_split,vort_split,ev_ref,od_ref,ev_symm,od_symm,map_zero,
    halfDual_zero,lapPair_zero,vortRate_zero,add_zero,zero_add] at d
  exact cancel_two d

theorem second_time (h : Solves P S k v U) (e : Spatial S k U y hs hk) :
    RealTime P S k (fun t => secondBlock (y t)) := by
  have cy := blockPair.continuous.comp_continuousOn e.1
  refine ⟨cy.snd,fun t ht => ⟨fun u => ?_,fun w => ?_⟩⟩
  · have d := all_flux h e (parity.symm (0,u)) ht
    simp only [mass_split,ev_symm,od_symm,map_zero,inner_zero_left,zero_add,
      flux_split,fluxRate_zero] at d
    exact cancel_two d
  have d := all_momentum h e (parity.symm (w,0)) ht
  simp only [lap_split,vort_split,ev_ref,od_ref,ev_symm,od_symm,map_zero,
    halfDual_zero,lapPair_zero,vortRate_zero,add_zero,zero_add] at d
  exact cancel_two d

end Stagnation.Wave
