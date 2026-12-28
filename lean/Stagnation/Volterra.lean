import Tearing.NA1
import Tearing.Evol3

/-! Duhamel evolution with a bounded time-dependent perturbation on any
finite interval. The free family needs only strong continuity, so the
same argument applies to a field with zero diffusivity. -/

open MeasureTheory Set Filter Topology Tearing Tearing.Par
noncomputable section
namespace Stagnation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

structure Propagator (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  E : ℝ → X →L[ℂ] X
  contract : ∀ t x, ‖E t x‖ ≤ ‖x‖
  strong : ∀ x, Continuous (fun t => E t x)
  init : ∀ x, E 0 x = x

namespace Propagator
variable (U : Propagator X)

theorem joint : Continuous (fun p : ℝ × X => U.E p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h : Tendsto (fun q : ℝ × X => U.E q.1 (q.2-p.2)) (𝓝 p) (𝓝 0) := by
    refine squeeze_zero_norm (fun q => U.contract _ _) ?_
    simpa using ((continuous_snd.sub continuous_const).norm.tendsto p :
      Tendsto (fun q : ℝ × X => ‖q.2-p.2‖) (𝓝 p) _)
  have e := h.add (((U.strong p.2).comp continuous_fst).tendsto p)
  rw [zero_add] at e
  exact e.congr fun q => by simp

variable {T : ℝ} (hT : 0 < T) (L : ℝ → X →L[ℂ] X)

def Solves (x : X) (y : Cc T X) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T, ext hT y t = U.E t x +
    ∫ s in (0:ℝ)..t, U.E (t-s) (L s (ext hT y s))

theorem start {x : X} {y : Cc T X} (h : U.Solves hT L x y) :
    ext hT y 0 = x := by simpa [U.init] using h 0 ⟨le_rfl,hT.le⟩

def integrand (l : ℝ) (y : Cc T X) (t s : ℝ) : X :=
  Real.exp (-l*(t-s)) • U.E (t-s) (L s (ext hT y s))

variable (hL : Continuous L)
include hL in
theorem kernel_cont (l : ℝ) (y : Cc T X) :
    Continuous (Function.uncurry (U.integrand hT L l y)) := by
  have hv := hL.clm_apply (ext_cont hT y)
  have cm := (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.exp (-l*(p.1-p.2)))).smul
    (U.joint.comp ((continuous_fst.sub continuous_snd).prodMk (hv.comp continuous_snd)))
  exact cm

def V (hL : Continuous L) (l : ℝ) (y : Cc T X) : Cc T X :=
  ⟨fun t => ∫ s in (0:ℝ)..t.val, U.integrand hT L l y t.val s,
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := 0) (μ := volume) (U.kernel_cont hT L hL l y) continuous_id).comp
        continuous_subtype_val⟩

theorem V_add (l : ℝ) (y z : Cc T X) :
    U.V hT L hL l (y+z) = U.V hT L hL l y + U.V hT L hL l z := by
  ext t
  have c : ∀ w, IntervalIntegrable (U.integrand hT L l w t) volume 0 t := fun w =>
    ((U.kernel_cont hT L hL l w).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t
  simp only [V,ContinuousMap.coe_mk,ContinuousMap.add_apply]
  rw [← intervalIntegral.integral_add (c y) (c z)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [integrand,ext_add,map_add,smul_add]

theorem V_smul (l : ℝ) (a : ℂ) (y : Cc T X) :
    U.V hT L hL l (a • y) = a • U.V hT L hL l y := by
  ext t
  simp only [V,ContinuousMap.coe_mk,ContinuousMap.smul_apply]
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [integrand,ext_smul,map_smul,smul_comm (Real.exp _)]

theorem V_bound {M l : ℝ} (hM : 0 ≤ M) (hl : 0 < l)
    (hm : ∀ t ∈ Icc 0 T, ‖L t‖ ≤ M) (y : Cc T X) : ‖U.V hT L hL l y‖ ≤ M/l * ‖y‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  let D := Real.exp (-(l*t.val)) * (M*‖y‖)
  have d : 0 ≤ D := by unfold D; positivity
  change ‖∫ s in (0:ℝ)..t.val, U.integrand hT L l y t.val s‖ ≤ _
  calc
    _ ≤ ∫ s in (0:ℝ)..t.val, D * Real.exp (l*s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
        (Eventually.of_forall fun s hs => ?_) ((by fun_prop :
          Continuous (fun s => D*Real.exp (l*s))).intervalIntegrable _ _)
      have h : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans t.2.2⟩
      unfold integrand
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      have a := (U.contract (t.val-s) _).trans (((L s).le_opNorm (ext hT y s)).trans
        (mul_le_mul (hm s h) (ext_le hT y s) (norm_nonneg _) hM))
      refine (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans_eq ?_
      rw [show -l*(t.val-s) = -(l*t.val)+l*s by ring,Real.exp_add]
      unfold D; ring
    _ ≤ D * (Real.exp (l*t.val) / l) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (vexp_int_le hl) d
    _ = _ := by unfold D; rw [Real.exp_neg]; field_simp

def free : X →L[ℂ] Cc T X :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => U.E t x,(U.strong x).comp continuous_subtype_val⟩
      map_add' := fun x y => by ext t; exact map_add (U.E t) x y
      map_smul' := fun a x => by ext t; exact map_smul (U.E t) a x }
    1 fun x => by
      rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
      exact fun t => U.contract _ _

def weight (l : ℝ) : Cc T X →L[ℂ] Cc T X :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun t => Real.exp (l*t.val) • y t,
        (by fun_prop : Continuous (fun t : Icc 0 T => Real.exp (l*t.val))).smul y.continuous⟩
      map_add' := fun y z => by ext t; exact smul_add _ _ _
      map_smul' := fun a y => by ext t; exact smul_comm (Real.exp (l*t.val)) a (y t) }
    (Real.exp (|l| *T)) fun y => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      change ‖Real.exp (l*t.val) • y t‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr
        (mul_le_mul (le_abs_self l) t.2.2 t.2.1 (abs_nonneg _)))
        (y.norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le

theorem weight_cancel (l : ℝ) (y : Cc T X) :
    weight l (weight (-l) y) = y := by
  ext t
  change Real.exp (l*t.val) • Real.exp (-l*t.val) • y t = y t
  rw [← mul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul]

theorem weighted_iff (l : ℝ) (x : X) (y : Cc T X) :
    U.Solves hT L x y ↔ weight (-l) y =
      weight (-l) (U.free x) + U.V hT L hL l (weight (-l) y) := by
  have e : ∀ t : Icc (0:ℝ) T, U.V hT L hL l (weight (-l) y) t =
      Real.exp (-l*t.val) • ∫ s in (0:ℝ)..t.val, U.E (t.val-s) (L s (ext hT y s)) := by
    intro t
    simp only [V,ContinuousMap.coe_mk]
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    have h : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.2.2⟩
    unfold integrand
    dsimp only
    rw [ext_eq hT _ h,ext_eq hT _ h]
    change Real.exp (-l*(t.val-s)) • U.E _ (L _ (Real.exp (-l*s) • y ⟨s,h⟩)) = _
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      ← mul_smul,← Real.exp_add,show -l*(t.val-s)+ -l*s = -l*t.val by ring]
  constructor
  · intro h
    ext t
    rw [ContinuousMap.add_apply,e]
    have a := h t t.2
    rw [ext_eq hT _ t.2] at a
    change Real.exp (-l*t.val) • y t = Real.exp (-l*t.val) • U.E t x + _
    rw [a,smul_add]
  intro h t ht
  have a := DFunLike.congr_fun h (⟨t,ht⟩ : Icc 0 T)
  rw [ContinuousMap.add_apply,e] at a
  rw [ext_eq hT _ ht]
  exact smul_right_injective X (Real.exp_pos (-l*t)).ne' (by dsimp only; rw [smul_add]; exact a)

include hL in
theorem wellposed : ∃ S : X →L[ℂ] Cc T X,
    ∀ x y, U.Solves hT L x y ↔ y = S x := by
  obtain ⟨m,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hL.continuousOn (s := Icc 0 T))
  let M := max m 1
  have hp : 0 < M := lt_max_of_lt_right one_pos
  let l := 2*M
  have hl : 0 < l := by unfold l; positivity
  let A : Cc T X →L[ℂ] Cc T X := LinearMap.mkContinuous
    { toFun := U.V hT L hL l
      map_add' := U.V_add hT L hL l
      map_smul' := U.V_smul hT L hL l } (M/l)
        (U.V_bound hT L hL hp.le hl fun t ht => (hm t ht).trans (le_max_left _ _))
  have a : ‖A‖ < 1 := by
    refine (LinearMap.mkContinuous_norm_le _ (by positivity : 0 ≤ M/l) _).trans_lt ?_
    rw [div_lt_one hl]; unfold l; linarith
  let B := Units.oneSub A a
  let R : Cc T X →L[ℂ] Cc T X := ↑B⁻¹
  have r : ∀ y : Cc T X, R (y - A y) = y := by
    intro y
    change ((↑B⁻¹ : Cc T X →L[ℂ] Cc T X) * ↑B) y = _
    rw [B.inv_mul]; rfl
  have s : ∀ y : Cc T X, R y - A (R y) = y := by
    intro y
    change ((↑B : Cc T X →L[ℂ] Cc T X) * ↑B⁻¹) y = _
    rw [B.mul_inv]; rfl
  refine ⟨(weight l).comp (R.comp ((weight (-l)).comp U.free)),fun x y => ?_⟩
  let g : Cc T X := weight (-l) (U.free x)
  rw [U.weighted_iff hT L hL l, ← sub_eq_iff_eq_add]
  change weight (-l) y - A (weight (-l) y) = g ↔ y = weight l (R g)
  constructor
  · intro e
    rw [← e,r,weight_cancel]
  intro e
  have c : weight (-l) (weight l (R g)) = R g := by
    simpa using weight_cancel (-l) (R g)
  rw [e,c,s]
end Propagator
end Stagnation
