import Stagnation.Plane.Skew

/-! Regularize the material equations, keeping the nonlinear dependence
on the test displacement inside a single compact integral. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {S t σ ν ε : ℝ} {f : Plane → ℝ} {Φ : Plane → Vec}

def term (ε : ℝ) (f : Plane → ℝ) (a : Field) (u : ℝ → Field) (t : ℝ) (z : Plane) :=
  f z * ⟪move (-(ε • z)) a,D t (u t)⟫_ℝ

structure Sum (f : Plane → ℝ) (g : ℝ → Plane → ℝ) (G : ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ (univ : Set Plane))
  supp : ∀ t z, f z = 0 → g t z = 0
  int : ∀ t ≥ 0, Integrable (g t)
  eq : ∀ t ≥ 0, (∫ z, g t z) = G t

namespace Sum
variable {g h : ℝ → Plane → ℝ} {G H : ℝ → ℝ}
theorem add (a : Sum f g G) (b : Sum f h H) :
    Sum f (fun t z => g t z+h t z) (fun t => G t + H t) :=
  ⟨a.cont.add b.cont,fun t z hz => by rw [a.supp t z hz,b.supp t z hz,add_zero],
    fun t p => (a.int t p).add (b.int t p),
    fun t p => by rw [integral_add (a.int t p) (b.int t p),a.eq t p,b.eq t p]⟩
theorem mul (a : Sum f g G) {c : ℝ → ℝ} (b : Continuous c) :
    Sum f (fun t z => c t*g t z) (fun t => c t*G t) :=
  ⟨(b.comp continuous_fst).continuousOn.mul a.cont,fun t z hz => by rw [a.supp t z hz,mul_zero],
    fun t p => (a.int t p).const_mul _,fun t p => by rw [integral_const_mul,a.eq t p]⟩

theorem diff {u : ℝ → Plane → ℝ} {U : ℝ → ℝ} (a : Sum f u U) (b : Sum f g G)
    (h : Smooth f) (d : ∀ z s, 0 < s → HasDerivAt (fun t => u t z) (g s z) s)
    (p : 0 < t) : HasDerivAt U (G t) t := by
  have c := compact_param (u := u) (v := g) (show t ∈ Ioo (t/2) (t+1) from
    ⟨half_lt_self p,by linarith⟩) (fun s hs =>
      a.cont.comp_continuous ((continuous_const (y := s)).prodMk continuous_id)
        (fun z => ⟨(half_pos p).le.trans hs.1,mem_univ _⟩))
    (b.cont.mono (fun z hz => ⟨(half_pos p).le.trans hz.1.1,hz.2⟩))
    (fun s hs z => d _ _ ((half_pos p).trans_le hs.1)) h.2.isCompact
    (fun s _ z hz => ⟨a.supp _ _ (image_eq_zero_of_notMem_tsupport hz),
      b.supp _ _ (image_eq_zero_of_notMem_tsupport hz)⟩)
  rw [b.eq _ p.le] at c
  exact c.congr_of_eventuallyEq (by
    filter_upwards [Ici_mem_nhds p] with s hs using (a.eq s hs).symm)
end Sum

theorem term_eq (p : Smooth f) (a : Field) (ε : ℝ) {v : ℝ → Field}
    (c : ContinuousOn v (Ici 0)) :
    Sum f (term ε f a v) (fun t => ⟪a,D t (reg ε f (v t))⟫_ℝ) := by
  have e (t : ℝ) (z : Plane) : term ε f a v t z =
      ⟪a,D t (f z • move (ε • z) (v t))⟫_ℝ := by
    rw [term,move_adj,neg_neg,D,liftV_move,map_smul,real_inner_smul_right]
  have b : Continuous (fun z : Plane => move (-(ε • z)) a) :=
    (move_cont a).comp (show Continuous (fun z : Plane => -(ε • z)) by fun_prop)
  refine ⟨?_,fun t z h => by rw [term,h,zero_mul],?_,?_⟩
  · have i : ContinuousOn (fun z : ℝ × Plane => D z.1 (v z.1)) (Ici 0 ×ˢ univ) :=
      (D_cont.continuousOn.clm_apply c).comp continuous_fst.continuousOn (fun _ h => h.1)
    exact (p.1.continuous.comp continuous_snd).continuousOn.mul
      ((b.comp continuous_snd).continuousOn.inner i)
  · intro t _
    refine (innerSL ℝ a).integrable_comp ((D t).integrable_comp (reg_int p ε (v t))) |>.congr ?_
    exact Eventually.of_forall fun z => (e t z).symm
  intro t _
  rw [reg,← (D t).integral_comp_comm (reg_int p ε _),
    ← integral_inner ((D t).integrable_comp (reg_int p ε _))]
  exact integral_congr_ae (Eventually.of_forall fun z => e t z)

theorem move_div (h : Nice Φ) (d : divTest Φ) (a : Plane) :
    divTest (fun x => Φ (a+x)) := by
  intro x
  rw [dr,dy,move_d h.1]
  exact d _

theorem move_test_d (h : Nice Φ) (z a : Plane) :
    asField ((h.move_nice z).d a) = move z (asField (h.d a)) := by
  rw [← move_test]
  apply Lp.ext
  filter_upwards [asField_ae ((h.move_nice z).d a),asField_ae ((h.d a).move_nice z)]
    with x i j
  rw [i,j,move_d h.1]

theorem move_test_dd (h : Nice Φ) (z a : Plane) :
    asField (((h.move_nice z).d a).d a) = move z (asField ((h.d a).d a)) := by
  rw [← move_test_d (h.d a) z a]
  apply Lp.ext
  filter_upwards [asField_ae (((h.move_nice z).d a).d a),
    asField_ae (((h.d a).move_nice z).d a)] with x i j
  rw [i,j,show (fun y => fderiv ℝ (fun u => Φ (z+u)) y a) =
    (fun y => fderiv ℝ Φ (z+y) a) by funext y; rw [move_d h.1]]

def rhs (hs : 0 < S) (σ ν ε : ℝ) (f : Plane → ℝ) (t : ℝ) (v w : Field) :=
  (1+σ) • J (reg ε f v) +
    ν • (Real.exp t^2 • rdd ε f (1,0) v + Real.exp (-t)^2 • rdd ε f (0,1) v) +
    (Real.exp (-t) • rd ε f (0,1) ((background S).atTime t w) +
      (-σ) • reg ε f (H ((gradient hs).atTime t w)))

theorem dir_pair (h : Nice Φ) (q : Smooth f) (p : 0 < ε) (a : Plane) (t : ℝ) (v : Field) :
    ⟪asField h,D t (rd ε f a v)⟫_ℝ = -⟪asField (h.d a),D t (reg ε f v)⟫_ℝ :=
  SpatialDeriv.skew (h.move_deriv a) ((deriv1 q p a v).lift (Dv t))

theorem dir_pair2 (h : Nice Φ) (q : Smooth f) (p : 0 < ε) (a : Plane) (t : ℝ) (v : Field) :
    ⟪asField h,D t (rdd ε f a v)⟫_ℝ = ⟪asField ((h.d a).d a),D t (reg ε f v)⟫_ℝ := by
  exact (SpatialDeriv.skew (h.move_deriv a) ((deriv2 q p a v).lift (Dv t))).trans
    ((congrArg Neg.neg (dir_pair (h.d a) q p a t v)).trans (neg_neg _))

theorem rhs_cont {v w : ℝ → Field} (hs : 0 < S) (σ ν ε : ℝ) (q : Smooth f)
    (cv : ContinuousOn v (Ici 0)) (cw : ContinuousOn w (Ici 0)) :
    ContinuousOn (fun t => rhs hs σ ν ε f t (v t) (w t)) (Ici 0) := by
  have i := reg_cont q ε
  have a := (background S).joint cw
  have b := H.continuous.comp_continuousOn ((gradient hs).joint cw)
  have r : Continuous (fun t : ℝ => Real.exp t^2) := by fun_prop
  have y : Continuous (fun t : ℝ => Real.exp (-t)^2) := by fun_prop
  exact (((continuousOn_const (c := 1+σ)).smul (J.continuous.comp_continuousOn
    (i.comp_continuousOn cv))).add ((continuousOn_const (c := ν)).smul
      ((r.continuousOn.smul ((rdd_cont q ε (1,0)).comp_continuousOn cv)).add
        (y.continuousOn.smul ((rdd_cont q ε (0,1)).comp_continuousOn cv))))).add
          (((Real.continuous_exp.comp continuous_neg).continuousOn.smul
            ((rd_cont q ε (0,1)).comp_continuousOn a)).add
              ((continuousOn_const (c := -σ)).smul (i.comp_continuousOn b)))

set_option maxHeartbeats 1200000 in
theorem weak_reg {v w : ℝ → Field} {hs : 0 < S} (h : Weak hs σ ν v w)
    (cv : ContinuousOn v (Ici 0)) (cw : ContinuousOn w (Ici 0))
    (q : Smooth f) (p : 0 < ε) (i : Nice Φ) (d : divTest Φ) (ht : 0 < t) :
    HasDerivAt (fun u => ⟪asField i,D u (reg ε f (v u))⟫_ℝ)
      ⟪asField i,D t (rhs hs σ ν ε f t (v t) (w t))⟫_ℝ t := by
  have A := term_eq q (asField i) ε cv
  have B := (term_eq q (asField i) ε (J.continuous.comp_continuousOn cv)).mul
    (continuous_const (y := (1+σ)))
  have C := ((term_eq q (asField i.r.r) ε cv).mul
    (show Continuous (fun u : ℝ => Real.exp u^2) by fun_prop)).add
    ((term_eq q (asField i.y.y) ε cv).mul
      (show Continuous (fun u : ℝ => Real.exp (-u)^2) by fun_prop))
  have G := (term_eq q (asField i.y) ε ((background S).joint cw)).mul
    (show Continuous (fun u : ℝ => -Real.exp (-u)) by fun_prop)
  have L := (term_eq q (asField i) ε
    (H.continuous.comp_continuousOn ((gradient hs).joint cw))).mul
      (continuous_const (y := -σ))
  have M := (B.add (C.mul (continuous_const (y := ν)))).add (G.add L)
  refine (A.diff M q ?_ ht).congr_deriv ?_
  · intro z s e
    let a := -(ε • z)
    have l := h (i.move_nice a) (move_div i d a) s e
    have r : asField (i.move_nice a).y = move a (asField i.y) := move_test_d i a _
    have x : asField (i.move_nice a).r.r = move a (asField i.r.r) := move_test_dd i a _
    have y : asField (i.move_nice a).y.y = move a (asField i.y.y) := move_test_dd i a _
    simp only [weakRate,r,x,y,move_test i a] at l
    refine (l.const_mul (f z)).congr_deriv ?_
    simp only [term,Function.comp_apply,a]; ring
  simp only [rhs,map_add,map_smul,inner_add_right,real_inner_smul_right,Function.comp_apply]
  rw [dir_pair2 i q p,dir_pair2 i q p,dir_pair i q p,J,reg_comm q ε Jv]
  change _ = (1+σ)*_ + ν*(Real.exp t^2*⟪asField i.r.r,_⟫_ℝ +
    Real.exp (-t)^2*⟪asField i.y.y,_⟫_ℝ) + (Real.exp (-t)* -⟪asField i.y,_⟫_ℝ + _)
  ring

end Stagnation.Cartesian
