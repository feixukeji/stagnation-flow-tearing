import Stagnation.Plane.Regularize

/-! Integration by parts through the unitary translation group.
The regularized magnetic transport is skew up to a uniformly bounded
commutator. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {f : Plane → ℝ} {ε S t : ℝ} {a : Plane} {v v' w w' : Field}

theorem SpatialDeriv.smul (h : SpatialDeriv a v v') (b : ℝ) :
    SpatialDeriv a (b • v) (b • v') := by
  unfold SpatialDeriv
  simp_rw [map_smul]
  exact HasDerivAt.const_smul b h

theorem SpatialDeriv.lift (h : SpatialDeriv a v v') (A : EndV) :
    SpatialDeriv a (liftV A v) (liftV A v') := by
  unfold SpatialDeriv
  simp_rw [liftV_move]
  exact (liftV A).hasFDerivAt.comp_hasDerivAt _ h

theorem SpatialDeriv.skew (h : SpatialDeriv a v v') (g : SpatialDeriv a w w') :
    ⟪v,w'⟫_ℝ = -⟪v',w⟫_ℝ := by
  have d := HasDerivAt.inner ℝ h g
  simp only [zero_smul,move_zero,move_ip] at d
  exact eq_neg_of_add_eq_zero_left (d.unique (hasDerivAt_const _ _))

theorem SpatialDeriv.vert {v v' : Field} (h : SpatialDeriv (0,1) v v') (q : Coef) (t : ℝ) :
    SpatialDeriv (0,1) (q.atTime t v) (q.atTime t v') := by
  unfold SpatialDeriv
  simp_rw [q.vertical]
  exact (q.atTime t).hasFDerivAt.comp_hasDerivAt _ h

def rd (ε : ℝ) (f : Plane → ℝ) (a : Plane) (v : Field) :=
  (-ε⁻¹) • reg ε (dir a f) v
def rdd (ε : ℝ) (f : Plane → ℝ) (a : Plane) (v : Field) :=
  (-ε⁻¹) • rd ε (dir a f) a v

theorem rd_cont (h : Smooth f) (ε : ℝ) (a : Plane) : Continuous (rd ε f a) :=
  (continuous_const (y := -ε⁻¹)).smul (reg_cont (h.d a) ε)
theorem rdd_cont (h : Smooth f) (ε : ℝ) (a : Plane) : Continuous (rdd ε f a) :=
  (continuous_const (y := -ε⁻¹)).smul (rd_cont (h.d a) ε a)

theorem deriv1 (h : Smooth f) (p : 0 < ε) (a : Plane) (v : Field) :
    SpatialDeriv a (reg ε f v) (rd ε f a v) := reg_deriv h a v p

theorem deriv2 (h : Smooth f) (p : 0 < ε) (a : Plane) (v : Field) :
    SpatialDeriv a (rd ε f a v) (rdd ε f a v) := (deriv1 (h.d a) p a v).smul _

theorem diffusion_sign (h : Smooth f) (p : 0 < ε) (a : Plane) (v : Field) :
    ⟪reg ε f v,rdd ε f a v⟫_ℝ ≤ 0 := by
  rw [(deriv1 h p a v).skew (deriv2 h p a v),real_inner_self_eq_norm_sq]
  exact neg_nonpos.mpr (sq_nonneg _)

theorem magnetic_sum (h : Smooth f) (p : 0 < ε) (S t : ℝ) (v w : Field) :
    ⟪reg ε f v,(background S).atTime t (rd ε f (0,1) w)⟫_ℝ +
    ⟪reg ε f w,(background S).atTime t (rd ε f (0,1) v)⟫_ℝ = 0 := by
  have a := (deriv1 h p (0,1) v).skew ((deriv1 h p (0,1) w).vert (background S) t)
  rw [a,← (background S).adj,real_inner_comm,neg_add_cancel]

def massK (f : Plane → ℝ) := ∫ z, ‖f z‖
def firstK (f : Plane → ℝ) := ∫ z, ‖f z‖*‖z‖
theorem massK_nn (f : Plane → ℝ) : 0 ≤ massK f := integral_nonneg (fun _ => norm_nonneg _)
theorem firstK_nn (f : Plane → ℝ) : 0 ≤ firstK f :=
  integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem reg_error (h : Smooth f) (p : 0 < ε) (hs : 0 < S) (ht : 0 ≤ t) (v : Field) :
    ‖reg ε f ((background S).atTime t v) - (background S).atTime t (reg ε f v)‖ ≤
      ε * (firstK f * shear S) * ‖v‖ := by
  let B := (background S).atTime t
  have i := reg_int h ε (B v)
  have j := B.integrable_comp (reg_int h ε v)
  have a : Integrable (fun z => ‖f z‖*‖z‖) :=
    (h.1.continuous.norm.mul continuous_norm).integrable_of_hasCompactSupport
      (h.2.norm.mul_right)
  rw [reg,reg,← B.integral_comp_comm (reg_int h _ _)]
  erw [← integral_sub i j]
  refine (norm_integral_le_of_norm_le (a.mul_const (ε*shear S*‖v‖)) ?_).trans_eq ?_
  · refine Eventually.of_forall fun z => ?_
    simp only [Function.comp_apply,map_smul,← smul_sub,norm_smul]
    have q := comm_est hs ht (ε • z) v
    rw [norm_smul,Real.norm_of_nonneg p.le] at q
    exact (mul_le_mul_of_nonneg_left q (norm_nonneg _)).trans_eq (by ring)
  rw [integral_mul_const,firstK]; ring

theorem rd_error (h : Smooth f) (p : 0 < ε) (hs : 0 < S) (ht : 0 ≤ t) (v : Field) :
    ‖rd ε f (0,1) ((background S).atTime t v) -
      (background S).atTime t (rd ε f (0,1) v)‖ ≤ firstK (dy f)*shear S*‖v‖ := by
  rw [rd,rd,map_smul,← smul_sub,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ p,← mul_assoc]
  exact reg_error h.y p hs ht v

end Stagnation.Cartesian
