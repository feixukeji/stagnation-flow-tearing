import Stagnation.Plane.Paths

/-! Bounded coefficients in material variables. In the energy estimate
only the field itself needs a Lipschitz bound. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {S : ℝ}

def shear (S : ℝ) := 10*β/δ S
theorem shear_pos (h : 0 < S) : 0 < shear S := by
  have := β_pos; have := mode_ds h; unfold shear; positivity

theorem bg_bound (S x : ℝ) : |bg S x| ≤ 4*β := by
  rw [bg,F,abs_mul,abs_of_pos β_pos,mul_comm]
  apply mul_le_mul_of_nonneg_right _ β_pos.le
  rcases lt_trichotomy (x/δ S) 0 with h|h|h
  · simpa [G_odd] using Comoving.G_le_four (neg_pos.mpr h)
  · simp [h]
  exact Comoving.G_le_four h

theorem grad_bound (hs : 0 < S) (x : ℝ) : |gradB S x| ≤ shear S := by
  have d := mode_ds hs
  have e : deriv F (x/δ S) = β*deriv G (x/δ S) := by
    rw [(F_deriv _).deriv,dG_eq,F]; ring
  have a (t : ℝ) (ht : 0 ≤ t) : |deriv G t| ≤ 10 :=
    le_trans (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg t])) (dG_bound ht)
  have j : |deriv G (x/δ S)| ≤ 10 := by
    rcases le_total 0 (x/δ S) with p|p
    · exact a _ p
    simpa [dG_eq,G_odd] using a _ (neg_nonneg.mpr p)
  rw [gradB,e,abs_div,abs_mul,abs_of_pos d,abs_of_pos β_pos,shear,mul_comm (10:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j β_pos.le) d.le

theorem bg_lip (hs : 0 < S) (x y : ℝ) :
    |bg S x - bg S y| ≤ shear S * |x-y| := by
  have d (s : ℝ) : HasDerivAt (bg S) (gradB S s) s := by
    have g := (F_deriv (s/δ S)).differentiableAt.hasDerivAt
    refine (g.comp s ((hasDerivAt_id' s).div_const (δ S))).congr_deriv ?_
    unfold gradB; ring
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := bg S) (fun u _ => (d u).differentiableAt) (C := shear S)
    (fun u _ => by rw [(d u).deriv,Real.norm_eq_abs]; exact grad_bound hs u)
    (mem_univ y) (mem_univ x)

structure Coef where
  f : ℝ → ℝ
  C : ℝ
  cont : Continuous f
  pos : 0 ≤ C
  bdd : ∀ x, |f x| ≤ C

namespace Coef
variable (q : Coef)

theorem mem (v : Field) : MemLp (fun z : Plane => q.f z.1 • v z) 2 volume := by
  refine MemLp.of_le_mul (Lp.memLp v)
    ((q.cont.comp continuous_fst).aestronglyMeasurable.smul (Lp.memLp v).aestronglyMeasurable)
    (c := q.C) (Eventually.of_forall fun z => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (q.bdd _) (norm_nonneg _)

def raw (v : Field) : Field := (q.mem v).toLp _
theorem raw_ae (v : Field) : ∀ᵐ z ∂volume, q.raw v z = q.f z.1 • v z := (q.mem v).coeFn_toLp

def op : EndF := LinearMap.mkContinuous
  { toFun := q.raw
    map_add' := fun v w => by
      apply Lp.ext
      filter_upwards [q.raw_ae (v+w),q.raw_ae v,q.raw_ae w,Lp.coeFn_add v w,
        Lp.coeFn_add (q.raw v) (q.raw w)] with x a b c d e
      rw [a,d,Pi.add_apply,e,Pi.add_apply,b,c,smul_add]
    map_smul' := fun r v => by
      apply Lp.ext
      filter_upwards [q.raw_ae (r • v),q.raw_ae v,Lp.coeFn_smul r v,Lp.coeFn_smul r (q.raw v)]
        with x a b c d
      rw [a,c,RingHom.id_apply,d,Pi.smul_apply,Pi.smul_apply,b,smul_comm] }
  q.C (fun v => by
    change ‖q.raw v‖ ≤ _
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [q.raw_ae v] with z h
    rw [h,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (q.bdd _) (norm_nonneg _))

def atTime (t : ℝ) := (pull t).comp (q.op.comp (pull (-t)))

theorem atTime_ae (t : ℝ) (v : Field) :
    ∀ᵐ z ∂volume, q.atTime t v z = q.f (Real.exp (-t)*z.1) • v z := by
  change ∀ᵐ z ∂volume, pull t (q.raw (pull (-t) v)) z = _
  filter_upwards [pull_ae t (q.raw (pull (-t) v)),
    (sweep_pres t).quasiMeasurePreserving.ae (q.raw_ae (pull (-t) v)),
    pull_ae t (pull (-t) v)] with z a b c
  rw [pull_inv] at c
  rw [a,b,← c]; rfl

theorem bound (t : ℝ) (v : Field) : ‖q.atTime t v‖ ≤ q.C*‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [q.atTime_ae t v] with z h
  rw [h,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (q.bdd _) (norm_nonneg _)

theorem joint {v : ℝ → Field} (c : ContinuousOn v (Ici 0)) :
    ContinuousOn (fun t => q.atTime t (v t)) (Ici 0) :=
  pull_cont continuousOn_id (q.op.continuous.comp_continuousOn
    (pull_cont continuous_neg.continuousOn c))

theorem adj (t : ℝ) (v w : Field) :
    ⟪q.atTime t v,w⟫_ℝ = ⟪v,q.atTime t w⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.atTime_ae t v,q.atTime_ae t w] with x a b
  rw [a,b,real_inner_smul_left,real_inner_smul_right]

theorem vertical (t h : ℝ) (v : Field) :
    move (h • ((0,1):Plane)) (q.atTime t v) = q.atTime t (move (h • ((0,1):Plane)) v) := by
  let z := h • ((0,1):Plane)
  apply Lp.ext
  filter_upwards [move_ae z (q.atTime t v),q.atTime_ae t (move z v),move_ae z v,
    (measurePreserving_add_left volume z).quasiMeasurePreserving.ae (q.atTime_ae t v)]
    with x a b c d
  exact a.trans (d.trans (by simp only [b,c,z,Prod.fst_add,Prod.smul_fst,smul_eq_mul,
    mul_zero,zero_add]))

end Coef

def background (S : ℝ) : Coef :=
  ⟨bg S,4*β,(bg_s S).continuous,by have := β_pos; positivity,bg_bound S⟩
def gradient (h : 0 < S) : Coef :=
  ⟨gradB S,shear S,(gradB_s S).continuous,(shear_pos h).le,grad_bound h⟩

theorem comm_est (hs : 0 < S) {t : ℝ} (ht : 0 ≤ t) (z : Plane) (v : Field) :
    ‖move z ((background S).atTime t v) - (background S).atTime t (move z v)‖ ≤
      shear S * ‖z‖ * ‖v‖ := by
  let M := (background S).atTime t
  rw [← move_norm z v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [move_ae z (M v),(background S).atTime_ae t (move z v),move_ae z v,
    (measurePreserving_add_left volume z).quasiMeasurePreserving.ae
      ((background S).atTime_ae t v),Lp.coeFn_sub (move z (M v)) (M (move z v))]
    with x a b c d e
  change ‖(move z (M v)-M (move z v)) x‖ ≤ _
  dsimp only [M] at *
  rw [e,Pi.sub_apply,a,b,d,c,← sub_smul,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (bg_lip hs _ _).trans (mul_le_mul_of_nonneg_left ?_ (shear_pos hs).le)
  rw [Prod.fst_add,mul_add,add_sub_cancel_right,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr ht))).trans (by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _)

end Stagnation.Cartesian
