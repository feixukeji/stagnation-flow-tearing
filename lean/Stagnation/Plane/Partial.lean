import MathlibImports
import Stagnation.Cauchy

/-! The test transform uses the positive phase, since the pairing with
the wave amplitudes is bilinear. The integral is in physical y units. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {f g : Plane → ℝ} {S k t : ℝ}

def phase (p y : ℝ) := Complex.exp (((p*y:ℝ):ℂ)*Complex.I)
def proj (S k t : ℝ) (f : Plane → ℝ) (x : ℝ) :=
  ∫ y, phase (Wave.K k t) y * f (δ S*x,y)

def shiftY (f : Plane → ℝ) (z : Plane) := z.2*f z
def shiftX (f : Plane → ℝ) (z : Plane) := z.1*f z
theorem sy (h : Smooth f) : Smooth (shiftY f) :=
  ⟨contDiff_snd.mul h.1,h.2.mul_left⟩
theorem sx (h : Smooth f) : Smooth (shiftX f) :=
  ⟨contDiff_fst.mul h.1,h.2.mul_left⟩

theorem support_bound {E : Type*} [Zero E] {f : Plane → E}
    (h : HasCompactSupport f) :
    ∃ R > 0, ∀ z, R ≤ |z.1| ∨ R ≤ |z.2| → f z = 0 := by
  obtain ⟨r,a⟩ := h.isCompact.isBounded.subset_ball 0
  refine ⟨max r 1,lt_max_of_lt_right one_pos,fun z b =>
    image_eq_zero_of_notMem_tsupport ?_⟩
  intro i
  have g := a i
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,
    Real.norm_eq_abs,Real.norm_eq_abs] at g
  exact b.elim (fun p => g.1.not_ge ((le_max_left _ _).trans p))
    (fun p => g.2.not_ge ((le_max_left _ _).trans p))

theorem compact_section {E : Type*} [Zero E] {f : Plane → E}
    (h : HasCompactSupport f) (x : ℝ) : HasCompactSupport (fun y => f (x,y)) := by
  obtain ⟨R,_,b⟩ := support_bound h
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
  intro y hy
  exact abs_le.mp (le_of_not_gt fun a => hy (b _ (Or.inr a.le)))

theorem phase_norm (p y : ℝ) : ‖phase p y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_int (h : Smooth f) (x p : ℝ) :
    Integrable (fun y => phase p y * f (x,y)) := by
  have c := h.1.continuous
  refine Continuous.integrable_of_hasCompactSupport (by unfold phase; fun_prop) ?_
  exact ((compact_section h.2 x).comp_left Complex.ofReal_zero).mul_left

theorem uniform_support (hs : 0 < S) (h : Smooth f) :
    ∃ R > 0, ∀ k t x, R ≤ |x| → proj S k t f x = 0 := by
  obtain ⟨R,r,g⟩ := support_bound h.2
  have a : 0 < δ S := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  refine ⟨R/δ S,by positivity,?_⟩
  intro k t x e
  have b : R ≤ |δ S*x| := by
    rw [abs_mul,abs_of_pos a,mul_comm]; exact (div_le_iff₀ a).mp e
  simp [proj,fun y => g (δ S*x,y) (Or.inl b)]

theorem proj_compact (hs : 0 < S) (h : Smooth f) (k t : ℝ) :
    HasCompactSupport (proj S k t f) := by
  obtain ⟨R,_,b⟩ := uniform_support hs h
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
  exact fun _ hz => abs_le.mp (le_of_not_gt fun a => hz (b k t _ a.le))

theorem proj_cont (h : Smooth f) (S k : ℝ) :
    Continuous (Function.uncurry (fun t x => proj S k t f x)) := by
  obtain ⟨R,r,g⟩ := support_bound h.2
  let v := fun (u : Plane) y => phase (Wave.K k u.1) y * f (δ S*u.2,y)
  have a : Continuous (Function.uncurry v) := by
    have := h.1.continuous
    unfold v Function.uncurry phase Wave.K
    fun_prop
  have q := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := v) (μ := volume) a (-R) R
  refine q.congr fun u => ?_
  rw [intervalIntegral.integral_of_le (neg_le_self r.le)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have l : R ≤ |y| := le_of_not_gt (fun p => hy ⟨(abs_lt.mp p).1,(abs_lt.mp p).2.le⟩)
  simp [v,g (δ S*u.2,y) (Or.inr l)]

theorem param {a b : ℝ → ℝ → ℂ} (ca : Continuous (Function.uncurry a))
    (cb : Continuous (Function.uncurry b)) {R : ℝ}
    (z : ∀ t y, R ≤ |y| → a t y = 0 ∧ b t y = 0)
    (d : ∀ t y, HasDerivAt (fun t => a t y) (b t y) t) (t : ℝ) :
    HasDerivAt (fun t => ∫ y, a t y) (∫ y, b t y) t := by
  let J := Icc (t-1) (t+1)
  let I := Icc (-R) R
  have c : ∀ t, Continuous (a t) := fun s =>
    ca.comp ((continuous_const (y := s)).prodMk continuous_id)
  have sp : HasCompactSupport (a t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      (fun y hy => abs_le.mp (le_of_not_gt fun e => hy (z t y e.le).1))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (J ×ˢ I)).exists_bound_of_continuousOn
    cb.continuousOn
  have bc : Continuous (b t) := cb.comp ((continuous_const (y := t)).prodMk continuous_id)
  have hz : Integrable (I.indicator (fun _ => M)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [I]))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := a) (F' := b)
    (s := J) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (c s).aestronglyMeasurable)
    ((c t).integrable_of_hasCompactSupport sp) bc.aestronglyMeasurable ?_ hz
    (Eventually.of_forall fun y s _ => d s y)).2
  refine Eventually.of_forall fun y u hu => ?_
  by_cases h : y ∈ I
  · rw [indicator_of_mem h]; exact hM (u,y) ⟨hu,h⟩
  rw [indicator_of_notMem h,(z u y (le_of_not_gt fun e => h (abs_le.mp e.le))).2,norm_zero]

theorem section_r (h : Smooth f) (a y x : ℝ) :
    HasDerivAt (fun x => f (a*x,y)) (a*dr f (a*x,y)) x := by
  have g := ((hasDerivAt_id' x).const_mul a).prodMk (hasDerivAt_const x y)
  refine (((h.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt x g).congr_deriv ?_
  change fderiv ℝ f (a*x,y) (a*1,0) = _
  rw [show ((a*1,0):Plane) = a • ((1,0):Plane) by simp,map_smul]; rfl

theorem section_y (h : Smooth f) (x y : ℝ) :
    HasDerivAt (fun y => f (x,y)) (dy f (x,y)) y := by
  have g := (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact ((h.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt y g

theorem proj_x (h : Smooth f) (S k t x : ℝ) :
    HasDerivAt (proj S k t f) (δ S * proj S k t (dr f) x) x := by
  let a := fun x y => phase (Wave.K k t) y * f (δ S*x,y)
  let b := fun x y => (δ S:ℂ) * (phase (Wave.K k t) y * dr f (δ S*x,y))
  have c := h.1.continuous
  have d := h.r.1.continuous
  obtain ⟨R,_,e⟩ := support_bound h.2
  obtain ⟨Q,_,g⟩ := support_bound h.r.2
  unfold proj
  rw [← integral_const_mul]
  refine param (a := a) (b := b) (R := max R Q) (by unfold a Function.uncurry phase; fun_prop)
    (by unfold b Function.uncurry phase; fun_prop) ?_ ?_ x
  · intro u y hy
    simp [a,b,e (δ S*u,y) (Or.inr ((le_max_left _ _).trans hy)),
      g (δ S*u,y) (Or.inr ((le_max_right _ _).trans hy))]
  intro u y
  refine ((section_r h (δ S) y u).ofReal_comp.const_mul _).congr_deriv ?_
  unfold b; push_cast; ring

theorem proj_good (hs : 0 < S) (h : Smooth f) (k t : ℝ) : Wave.Good (proj S k t f) := by
  refine ⟨?_,proj_compact hs h k t⟩
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun x => (proj_x h S k t x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (proj_x h S k t x).differentiableAt,by simp,?_⟩
    rw [show deriv (proj S k t f) = _ from funext fun x => (proj_x h S k t x).deriv]
    exact contDiff_const.mul (ih h.r)

end Stagnation.Cartesian
