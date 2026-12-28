import Stagnation.Volterra
import Stagnation.Potential

/-! The heat propagator on either half-line energy space, built from the
inverse of -∂² + 1. The coefficient of diffusion may vanish. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation

namespace Propagator
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℂ X] [NormedSpace ℂ Y]

def product (A : Propagator X) (B : Propagator Y) : Propagator (X × Y) where
  E := fun t => (A.E t).prodMap (B.E t)
  init := fun x => Prod.ext (A.init x.1) (B.init x.2)
  contract := fun t x => max_le_max (A.contract t x.1) (B.contract t x.2)
  strong := fun x => (A.strong x.1).prodMk (B.strong x.2)

end Propagator

namespace Comoving
variable (X : Submodule ℂ H1) [CompleteSpace X]

/-- L² embedding and weak derivative in material space. -/
def val : X →L[ℂ] L2 := H1.toL2.comp X.subtypeL
def dx : X →L[ℂ] L2 := H1.d.comp X.subtypeL

def mass : X →L[ℂ] X := (val X).adjoint.comp (val X)
theorem mass_pos : (mass X).IsPositive := (val X).isPositive_adjoint_comp_self

theorem mass_inj : Function.Injective (mass X) := by
  intro u v h
  have h' : mass X (u-v) = 0 := by rw [map_sub,h,sub_self]
  have e := congrArg (fun y => ⟪u-v,y⟫_ℂ) h'
  change ⟪u-v,(val X).adjoint (val X (u-v))⟫_ℂ = ⟪u-v,(0:X)⟫_ℂ at e
  rw [ContinuousLinearMap.adjoint_inner_right,inner_zero_right,inner_self_eq_zero,
    map_sub] at e
  exact Subtype.ext (H1.toL2_injective (sub_eq_zero.mp e))

/-- Stiffness plus c times mass, represented in the fixed H¹ norm. -/
def elliptic (c : ℝ) : X →L[ℂ] X := (dx X).adjoint.comp (dx X) + (c:ℂ) • mass X

theorem elliptic_form (c : ℝ) (u v : X) : ⟪v,elliptic X c u⟫_ℂ =
    ⟪dx X v,dx X u⟫_ℂ + (c:ℂ)*⟪val X v,val X u⟫_ℂ := by
  simp only [elliptic,mass,add_apply,ContinuousLinearMap.comp_apply,
    smul_apply,inner_add_right,inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]

theorem elliptic_unit {c : ℝ} (hc : 0 < c) : IsUnit (elliptic X c) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  apply bijective_of_coercive _ (lt_min one_pos hc)
  intro u
  have d : ⟪u,elliptic X c u⟫_ℂ = ipk (√c) u u := by
    rw [elliptic_form,ipk,← Complex.ofReal_pow,Real.sq_sqrt hc.le]
    rfl
  rw [d,ipk_self,Complex.norm_real,Real.norm_of_nonneg (nk2_nonneg _ _)]
  have b := nk2_ge (k := √c) (u:H1)
  rw [Real.sq_sqrt hc.le] at b
  exact b

def inverse (c : ℝ) : X →L[ℂ] X := Ring.inverse (elliptic X c)

theorem inverse_eq {c : ℝ} (hc : 0 < c) (v : X) :
    elliptic X c (inverse X c v) = v := by
  change (elliptic X c * Ring.inverse (elliptic X c)) v = v
  rw [Ring.mul_inverse_cancel _ (elliptic_unit X hc)]; rfl

theorem inverse_cont {c : ℝ} (hc : 0 < c) : ContinuousAt (inverse X) c := by
  have e : Continuous (elliptic X) := by unfold elliptic; fun_prop
  have u := elliptic_unit X hc
  exact (NormedRing.inverse_continuousAt u.unit).comp (f := elliptic X)
    e.continuousAt

/-- For t>0 the multiplier for an eigenvalue r of mass is exp(-ν t/r).
For t≤0 extend by the identity to avoid a discontinuous integration kernel. -/
def heatMap (ν t : ℝ) : X →L[ℂ] X :=
  if 0 < ν ∧ 0 < t then Sg (mass X) ν t else 1

theorem heat_strong (ν : ℝ) (u : X) : Continuous (fun t => heatMap X ν t u) := by
  by_cases hv : 0 < ν
  · apply continuous_iff_continuousAt.mpr
    intro t
    rcases lt_trichotomy t 0 with h | rfl | h
    · apply (continuousAt_const (y := u)).congr
      filter_upwards [gt_mem_nhds h] with s hs
      simp [heatMap,not_lt.mpr hs.le]
    · rw [continuousAt_iff_continuous_left_right,← continuousWithinAt_Ioi_iff_Ici]
      constructor
      · refine (continuousWithinAt_const (b := u)).congr ?_ (by simp [heatMap])
        intro s hs; simp [heatMap,not_lt.mpr (mem_Iic.mp hs)]
      · change Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (heatMap X ν 0 u))
        have hz : heatMap X ν 0 u = u := by simp [heatMap]
        rw [hz]
        refine (Sg_strong (mass_pos X) hv (mass_inj X) u).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [heatMap,if_pos ⟨hv,hs⟩]
    · refine ((Sg_cont (mass_pos X) hv h).clm_apply (continuousAt_const (y := u))).congr ?_
      filter_upwards [lt_mem_nhds h] with s hs
      rw [heatMap,if_pos ⟨hv,hs⟩]
  simp [heatMap,hv]; exact continuous_const

def heat (ν : ℝ) : Propagator X where
  E := heatMap X ν
  init := fun u => by simp [heatMap]
  contract := by
    intro t u
    unfold heatMap
    split_ifs with h
    · simpa using (Sg (mass X) ν t).le_of_opNorm_le (Sg_norm (mass_pos X) h.1 t) u
    exact le_rfl
  strong := heat_strong X ν

theorem heat_zero (t : ℝ) : (heat X 0).E t = 1 := by simp [heat,heatMap]
end Comoving
end Stagnation
