import Stagnation.FixedTest
import Stagnation.Dense

/-! Extend fixed-test derivative identities by integrating in time and
using continuity in the test. The right side need not be uniformly
bounded over the unit sphere of the original test norm. -/
open Set Filter Topology MeasureTheory Tearing
open scoped InnerProductSpace ComplexConjugate
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

theorem extend_space {E : Type*} [TopologicalSpace E] {A : Set E} (ha : Dense A)
    {f g : E → ℝ → ℂ} (cf : Continuous f.uncurry) (cg : Continuous g.uncurry)
    (d : ∀ x ∈ A, ∀ t > 0, HasDerivAt (f x) (g x t) t) :
    ∀ x, ∀ t > 0, HasDerivAt (f x) (g x t) t := by
  have z : ∀ t ≥ 0, ∀ x, (∫ s in (0:ℝ)..t, g x s) = f x t - f x 0 := by
    intro t ht
    have l : Continuous (fun x => ∫ s in (0:ℝ)..t, g x s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := g) cg _ _
    have r : Continuous (fun x => f x t - f x 0) :=
      (cf.comp (continuous_id.prodMk (continuous_const (y := t)))).sub
        (cf.comp (continuous_id.prodMk (continuous_const (y := (0:ℝ)))))
    have e : A ⊆ {x | (∫ s in (0:ℝ)..t, g x s) = f x t - f x 0} := by
      intro x hx
      have l : Continuous (g x) := cg.comp ((continuous_const (y := x)).prodMk continuous_id)
      have r : Continuous (f x) := cf.comp ((continuous_const (y := x)).prodMk continuous_id)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht r.continuousOn
        (fun u hu => d x hx u hu.1) (l.intervalIntegrable _ _)
    exact fun x => closure_minimal e (isClosed_eq l r) (ha x)
  intro x t ht
  have c : Continuous (g x) := cg.comp ((continuous_const (y := x)).prodMk continuous_id)
  have h := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  refine (h.add_const (f x 0)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [z u hu.le x, sub_add_cancel]

def refTest (u : H1R) : H1R :=
  parity.symm (mass Even (ev u),mass H10 (od u))

theorem ev_ref (u : H1R) : ev (refTest u) = mass Even (ev u) :=
  congrArg Prod.fst (parity.apply_symm_apply _)
theorem od_ref (u : H1R) : od (refTest u) = mass H10 (od u) :=
  congrArg Prod.snd (parity.apply_symm_apply _)
theorem ref_cont : Continuous refTest :=
  parity.symm.continuous.comp (((mass Even).continuous.comp halves.continuous.fst).prodMk
    ((mass H10).continuous.comp halves.continuous.snd))
theorem ref_probe {φ : ℝ → ℂ} (p : Good φ) : refTest (probe (p.lap 1) 0) = probe p 0 := by
  apply parity.injective
  exact Prod.ext ((ev_ref _).trans (ref_split p).1) ((od_ref _).trans (ref_split p).2)

def refDual (b : ℝ) (u : H1R) := u + ((b:ℂ)-1) • refTest u

theorem ref_dual (b : ℝ) (u v : H1R) : ip0 v (refDual b u) = scaledIP b v (refTest u) := by
  have j : ip0 v u = ip0 v (refTest u) + ip1 v (refTest u) := by
    have e := ell_split 1 v (refTest u)
    rw [scaledIP,Complex.ofReal_one,one_mul,add_comm (ip1 _ _),ell_decomp,ell_decomp,
      ev_ref,od_ref, mass_form, mass_form] at e
    rw [e,mass_split]
    simp only [mass_form,Complex.ofReal_one,sub_self,zero_mul,add_zero]
  rw [refDual,scaledIP]
  unfold ip0 at j ⊢
  rw [map_add,map_smul,inner_add_right,inner_smul_right,j]
  ring

theorem pair_cont {Z : Type*} [TopologicalSpace Z] {u v : Z → H1R} (a : Continuous u)
    (b : Continuous v) : Continuous (fun z => ip0 (u z) (v z)) :=
  (H1R.toL.continuous.comp a).inner (H1R.toL.continuous.comp b)

theorem full_lap_cont {Z : Type*} [TopologicalSpace Z] (S k : ℝ) {u v : Z → H1R}
    {t : Z → ℝ} (ct : Continuous t) (a : Continuous u) (b : Continuous v) :
    Continuous (fun z => physicalLap S k (t z) (u z) (v z)) := by
  have d : Continuous (fun z => ip1 (u z) (v z)) :=
    (H1R.d.continuous.comp a).inner (H1R.d.continuous.comp b)
  have c1 : Continuous (fun z => (Real.exp (2*t z):ℂ)) := by fun_prop
  exact c1.mul (d.add ((Complex.continuous_ofReal.comp
    ((c_cont S k).comp (clock_cont.comp ct))).mul (pair_cont a b)))

theorem full_mag_cont {Z : Type*} [TopologicalSpace Z] {u v : Z → H1R} {s : Z → ℝ}
    (cs : Continuous s) (a : Continuous u) (b : Continuous v) :
    Continuous (fun z => mag (s z) (u z) (v z)) := by
  simp_rw [mag_split]
  have e := halves.continuous.comp a
  have f := halves.continuous.comp b
  have c1 := field_time_cont.comp cs
  exact continuous_const.mul
    ((((val Even).continuous.comp e.fst).inner
      (c1.clm_apply ((val H10).continuous.comp f.snd))).add
    (((val H10).continuous.comp e.snd).inner (c1.clm_apply ((val Even).continuous.comp f.fst))))

theorem full_stress_cont {Z : Type*} [TopologicalSpace Z] (S k : ℝ)
    {u v : Z → H1R} {s : Z → ℝ} (cs : Continuous s) (a : Continuous u) (b : Continuous v) :
    Continuous (fun z => stress (c S k (s z)) (s z) (u z) (v z)) := by
  simp_rw [stress_split]
  have e := halves.continuous.comp a
  have f := halves.continuous.comp b
  exact continuous_const.mul ((e.snd.inner
    (((force_cont Even H10 S k).comp cs).clm_apply f.fst)).add (e.fst.inner
      (((force_cont H10 Even S k).comp cs).clm_apply f.snd)))

end Stagnation.Wave
