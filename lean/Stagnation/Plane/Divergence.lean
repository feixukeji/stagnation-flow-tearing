import Stagnation.Plane.Background

/-! The fixed solenoidal space in material coordinates. Orthogonality
to compact solenoidal tests is extended using the one-frequency
gradient criterion; no pressure regularity is assumed. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {Φ : Plane → Vec} {v : Field} {f : Plane → ℝ}

def annihilates (v : Field) : Prop := ∀ {Φ}, ∀ p : Nice Φ, divTest Φ → ⟪asField p,v⟫_ℝ = 0

theorem rotate (h : Smooth f) : Nice (vector (fun z => -dy f z) (dr f)) ∧
    divTest (vector (fun z => -dy f z) (dr f)) := by
  have p := nice_vec (show Smooth (fun z => -dy f z) from ⟨h.y.1.neg,h.y.2.neg⟩) h.r
  refine ⟨p,fun z => ?_⟩
  rw [dr,dy,← p.coord_d (1,0) 0 z,← p.coord_d (0,1) 1 z]
  change fderiv ℝ (fun z => -dy f z) z (1,0) + dy (dr f) z = 0
  rw [fderiv_fun_neg]
  change -dr (dy f) z + dy (dr f) z = 0
  rw [h.mixed,neg_add_cancel]

theorem curl_of_annihilates (a : annihilates v) : Relation v 1 0 (-1) := by
  intro f h
  have g := (pair_eq (rotate h).1 v).trans (a _ (rotate h).2)
  have i : Integrable (fun z => dr f z * v z 1) := h.r.mem.integrable_mul (component_mem v 1)
  have j : Integrable (fun z => dy f z * v z 0) := h.y.mem.integrable_mul (component_mem v 0)
  rw [← integral_const_mul,← integral_add i (j.const_mul (-1))]
  refine Eq.trans ?_ g
  rw [pair]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply]
  change _ = -dy f x*v x 0 + dr f x*v x 1
  ring

theorem annihilates_sol (a : annihilates v) {w : Field} (hw : w ∈ sol) : ⟪w,v⟫_ℝ = 0 := by
  have p := mode_ds (show (0:ℝ) < 1 from one_pos)
  have i := tensor_zero (curl_of_annihilates a) p (length_pos 0)
  have e : ⟪longitudinal one_pos 0 v,longitudinal one_pos 0 w⟫_ℂ = 0 := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [tensor_modes i,transformed_sol one_pos 0 hw,ae_μp_pos] with k h l hk
    rw [neg_one_mul,mul_neg,mode_scale one_pos,Complex.ofReal_neg,neg_mul_neg] at h
    exact gradient_orthogonal (Wave.κ_pos one_pos hk 0) h l
  rw [real_inner_comm,longitudinal_inner one_pos 0,e,Complex.zero_re,mul_zero]

theorem grad_nice (h : Smooth f) : Nice (grad f) := nice_vec h.r h.y

theorem sol_test : v ∈ sol ↔ ∀ {f}, ∀ h : Smooth f, ⟪asField (grad_nice h),v⟫_ℝ = 0 := by
  constructor
  · intro e f h
    exact (Submodule.mem_orthogonal _ _).mp e _
      (Submodule.subset_span ⟨f,h.1,h.2,asField_ae _⟩)
  intro e
  apply (Submodule.mem_orthogonal _ _).mpr
  intro w hw
  induction hw using Submodule.span_induction with
  | zero => exact inner_zero_left _
  | add _ _ _ _ a b => rw [inner_add_left,a,b,add_zero]
  | smul _ _ _ a => rw [inner_smul_left,a,mul_zero]
  | mem w hw =>
    obtain ⟨f,p,q,a⟩ := hw
    have h : Smooth f := ⟨p,q⟩
    rw [show w = asField (grad_nice h) from Lp.ext (a.trans (asField_ae _).symm)]
    exact e h

theorem smooth_move (h : Smooth f) (a : Plane) : Smooth (fun x => f (a+x)) :=
  ⟨h.1.comp (contDiff_const.add contDiff_id),h.2.comp_homeomorph (Homeomorph.addLeft a)⟩

theorem Nice.move_nice (h : Nice Φ) (a : Plane) : Nice (fun x => Φ (a+x)) :=
  ⟨h.1.comp (contDiff_const.add contDiff_id),h.2.comp_homeomorph (Homeomorph.addLeft a)⟩

theorem move_test (p : Nice Φ) (a : Plane) :
    asField (p.move_nice a) = move a (asField p) := by
  apply Lp.ext
  filter_upwards [asField_ae (p.move_nice a),move_ae a (asField p),
    (measurePreserving_add_left volume a).quasiMeasurePreserving.ae (asField_ae p)] with x i j k
  exact i.trans (j.trans k).symm

theorem move_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Plane → E}
    (h : ContDiff ℝ ∞ u) (a x : Plane) :
    fderiv ℝ (fun x => u (a+x)) x = fderiv ℝ u (a+x) := by
  have t := ((h.differentiable (by simp)) (a+x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_add a)
  exact t.fderiv.trans (by apply ContinuousLinearMap.ext; intro; rfl)

theorem move_sol (hv : v ∈ sol) (a : Plane) : move a v ∈ sol := by
  apply sol_test.mpr
  intro f h
  have g : move (-a) (asField (grad_nice h)) = asField (grad_nice (smooth_move h (-a))) := by
    rw [← move_test]
    apply Lp.ext
    filter_upwards [asField_ae ((grad_nice h).move_nice (-a)),
      asField_ae (grad_nice (smooth_move h (-a)))] with x i j
    rw [i,j,grad,grad,dr,dy,dr,dy,move_d h.1]
  rw [← neg_neg a,← move_adj,g]
  exact sol_test.mp hv (smooth_move h (-a))

def affine (t : ℝ) : Plane →L[ℝ] Plane :=
  (Real.exp (-t) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Real.exp t • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem sweep_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Plane → E}
    (h : ContDiff ℝ ∞ u) (t : ℝ) (x : Plane) :
    fderiv ℝ (fun x => u (sweep (-t) x)) x =
      (fderiv ℝ u (sweep (-t) x)).comp (affine (-t)) :=
  ((h.differentiable (by simp) _).hasFDerivAt.comp x (affine (-t)).hasFDerivAt).fderiv

theorem sweep_r {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Plane → E}
    (h : ContDiff ℝ ∞ u) (t : ℝ) (x : Plane) :
    dr (fun x => u (sweep (-t) x)) x = Real.exp t • dr u (sweep (-t) x) := by
  rw [dr,sweep_d h,ContinuousLinearMap.comp_apply,
    show affine (-t) (1,0) = Real.exp t • ((1,0) : Plane) by simp [affine],map_smul]; rfl

theorem sweep_y {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Plane → E}
    (h : ContDiff ℝ ∞ u) (t : ℝ) (x : Plane) :
    dy (fun x => u (sweep (-t) x)) x = Real.exp (-t) • dy u (sweep (-t) x) := by
  rw [dy,sweep_d h,ContinuousLinearMap.comp_apply,
    show affine (-t) (0,1) = Real.exp (-t) • ((0,1) : Plane) by simp [affine],map_smul]; rfl

def sweepHomeo (t : ℝ) : Plane ≃ₜ Plane where
  toFun := sweep (-t)
  invFun := sweep t
  left_inv := sweep_inv t
  right_inv := by intro x; simpa using sweep_inv (-t) x
  continuous_toFun := (affine (-t)).continuous
  continuous_invFun := (affine t).continuous

theorem sol_pull (hv : v ∈ sol) (t : ℝ) : D (-t) (pull t v) ∈ sol := by
  apply sol_test.mpr
  intro f h
  have g : Smooth (fun x => f (sweep (-t) x)) :=
    ⟨h.1.comp (affine (-t)).contDiff,h.2.comp_homeomorph (sweepHomeo t)⟩
  have e : pull (-t) (D (-t) (asField (grad_nice h))) = asField (grad_nice g) := by
    rw [D,liftV_pull]
    apply Lp.ext
    filter_upwards [liftV_ae (Dv (-t)) (pull (-t) (asField (grad_nice h))),
      pull_ae (-t) (asField (grad_nice h)),(sweep_pres (-t)).quasiMeasurePreserving.ae
        (asField_ae (grad_nice h)),asField_ae (grad_nice g)] with x a b c i
    rw [a,b,c,i,Dv_eq,neg_neg,grad,grad,sweep_r h.1,sweep_y h.1]; rfl
  rw [← D_adj,real_inner_comm,pull_adj,e,real_inner_comm]
  exact sol_test.mp hv g

end Stagnation.Cartesian
