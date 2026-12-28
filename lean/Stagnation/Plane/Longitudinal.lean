import Stagnation.Plane.Partial

/-! The time derivative of a projected test and the two spatial
derivatives in sheet units. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {f g : Plane → ℝ} {S k t : ℝ}

def changeTest (S k t : ℝ) (f : Plane → ℝ) (x : ℝ) :=
  -Complex.I * Wave.K k t * proj S k t (shiftY f) x

theorem time_phase (k y t : ℝ) :
    HasDerivAt (fun s => phase (Wave.K k s) y)
      (-Complex.I * Wave.K k t * y * phase (Wave.K k t) y) t := by
  refine ((((((hasDerivAt_id' t).fun_neg.exp.const_mul k).mul_const y).ofReal_comp).mul_const
    Complex.I).cexp).congr_deriv ?_
  unfold phase Wave.K; push_cast; ring

theorem proj_t (h : Smooth f) (S k t x : ℝ) :
    HasDerivAt (fun s => proj S k s f x) (changeTest S k t f x) t := by
  let a := fun u y => phase (Wave.K k u) y * f (δ S*x,y)
  let b := fun u y => -Complex.I * Wave.K k u *
    (phase (Wave.K k u) y * shiftY f (δ S*x,y))
  have c := h.1.continuous
  have d := (sy h).1.continuous
  obtain ⟨R,_,e⟩ := support_bound h.2
  unfold changeTest proj
  rw [← integral_const_mul]
  refine param (a := a) (b := b) (R := R)
    (by unfold a Function.uncurry phase Wave.K; fun_prop)
    (by unfold b Function.uncurry phase Wave.K; fun_prop) ?_ ?_ t
  · intro u y hy; simp [a,b,shiftY,e (δ S*x,y) (Or.inr hy)]
  intro u y
  refine ((time_phase k y u).mul_const _).congr_deriv ?_
  simp only [b,shiftY,Complex.ofReal_mul]; ring

theorem proj_y (h : Smooth f) (S k t x : ℝ) :
    proj S k t (dy f) x = -Complex.I*Wave.K k t*proj S k t f x := by
  let p := Wave.K k t
  have d : ∀ y, HasDerivAt (phase p) (Complex.I*p*phase p y) y := by
    intro y
    refine ((((hasDerivAt_id' y).const_mul p).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
    unfold phase; push_cast; ring
  have i := phase_int h (δ S*x) p
  have j : Integrable (fun y => (Complex.I*p*phase p y)* f (δ S*x,y)) := by
    simp_rw [mul_assoc (Complex.I * (p:ℂ))]
    exact i.const_mul _
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := phase p) (v := fun y => (f (δ S*x,y):ℂ))
    (u' := fun y => Complex.I*p*phase p y) (v' := fun y => Complex.ofReal (dy f (δ S*x,y)))
    (fun y _ => d y) (fun y _ => (section_y h _ y).ofReal_comp)
    (phase_int h.y (δ S*x) p) j i
  simp_rw [mul_assoc (Complex.I * (p:ℂ))] at e
  rw [integral_const_mul] at e
  exact e.trans (by unfold p proj; ring)

theorem proj_add (h : Smooth f) (j : Smooth g) (S k t x : ℝ) :
    proj S k t (fun z => f z+g z) x = proj S k t f x + proj S k t g x := by
  unfold proj
  simp_rw [Complex.ofReal_add,mul_add]
  exact integral_add (phase_int h _ _) (phase_int j _ _)

theorem proj_mul (a : ℝ → ℝ) (f : Plane → ℝ) (S k t x : ℝ) :
    proj S k t (fun z => a z.1*f z) x = a (δ S*x)*proj S k t f x := by
  unfold proj
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by push_cast; ring

theorem proj_y_shift (h : Smooth f) (S k t x : ℝ) :
    proj S k t (shiftY (dy f)) x = changeTest S k t f x - proj S k t f x := by
  have e : dy (shiftY f) = fun z => f z + shiftY (dy f) z := by
    funext z
    have a := ((hasDerivAt_id' z.2).fun_mul (section_y h z.1 z.2)).deriv
    have b := (section_y (sy h) z.1 z.2).deriv
    exact b.symm.trans (a.trans (by simp [shiftY]))
  have v := proj_y (sy h) S k t x
  rw [e,proj_add h (sy h.y)] at v
  unfold changeTest
  linear_combination v

theorem proj_dx (h : Smooth f) (S k t x : ℝ) :
    deriv (proj S k t f) x = δ S * proj S k t (dr f) x := (proj_x h S k t x).deriv

theorem proj_dxx (h : Smooth f) (S k t x : ℝ) :
    deriv (deriv (proj S k t f)) x = (δ S:ℂ)^2 * proj S k t (dr (dr f)) x := by
  rw [show deriv (proj S k t f) = _ from funext (proj_dx h S k t)]
  exact ((proj_x h.r S k t x).const_mul (δ S:ℂ)).deriv.trans (by ring)

theorem proj_div {Φ : Plane → Vec} (a : ContDiff ℝ ∞ Φ) (b : HasCompactSupport Φ)
    (h : divTest Φ) (S k t x : ℝ) :
    deriv (proj S k t (fun z => Φ z 0)) x =
      Complex.I * Wave.κ S k t * proj S k t (fun z => Φ z 1) x := by
  let f := fun i : Fin 2 => fun z => Φ z i
  let π := fun i : Fin 2 => (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  have sm : ∀ i, Smooth (f i) := fun i =>
    ⟨(π i).contDiff.comp a,b.comp_left (g := π i) (map_zero _)⟩
  have e : dr (f 0) = fun z => (-1:ℝ)*dy (f 1) z := by
    funext z
    have d (i : Fin 2) : fderiv ℝ (f i) z =
        (π i).comp (fderiv ℝ Φ z) :=
      ((π i).hasFDerivAt.comp z
        (a.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [dr,dy,d,d]
    change dr Φ z 0 = -1*dy Φ z 1
    linarith [h z]
  change deriv (proj S k t (f 0)) x = _ * proj S k t (f 1) x
  rw [proj_dx (sm 0),e,proj_mul (fun _ => -1),proj_y (sm 1),Wave.κ]
  push_cast; ring

def packet (hs : 0 < S) (h : Smooth f) (k t : ℝ) : LLn :=
  H1R.toL (Wave.probe (proj_good hs h k t) 0)

theorem packet_ae (hs : 0 < S) (h : Smooth f) (k t : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), packet hs h k t x = conj (proj S k t f x) := by
  filter_upwards [Wave.probe_val (proj_good hs h k t) 0] with x hx
  simpa [packet,Wave.pull] using hx

theorem packet_deriv (hs : 0 < S) (h : Smooth f) (k t : ℝ) :
    HasDerivAt (packet hs h k)
      (conj (-Complex.I*Wave.K k t) • packet hs (sy h) k t) t := by
  have g : ∀ s, ∀ᵐ x ∂(volume : Measure ℝ),
      (conj (-Complex.I*Wave.K k s) • packet hs (sy h) k s : LLn) x =
        conj (changeTest S k s f x) := by
    intro s
    filter_upwards [packet_ae hs (sy h) k s,
      Lp.coeFn_smul (conj (-Complex.I*Wave.K k s)) (packet hs (sy h) k s)]
      with x a b
    rw [b,Pi.smul_apply,smul_eq_mul,a,changeTest,← map_mul]
  obtain ⟨R,r,a⟩ := uniform_support hs h
  obtain ⟨Q,q,b⟩ := uniform_support hs (sy h)
  have c : Continuous (Function.uncurry (fun s x => changeTest S k s f x)) := by
    have u : Continuous (fun z : Plane => -Complex.I * Wave.K k z.1) := by
      unfold Wave.K; fun_prop
    exact u.mul (proj_cont (sy h) S k)
  refine Wave.derivative_L2 (packet_ae hs h k) g
    (Complex.continuous_conj.comp (proj_cont h S k)) (Complex.continuous_conj.comp c)
    (fun s x => Wave.conj_deriv (proj_t h S k s x)) t (lt_max_of_lt_left r : 0 < max R Q) ?_
  intro s _ x hx
  simp [changeTest,a k s x ((le_max_left _ _).trans hx),b k s x ((le_max_right _ _).trans hx)]

end Stagnation.Cartesian
