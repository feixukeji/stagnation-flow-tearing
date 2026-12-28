import MathlibImports
import Stagnation.Plane.Longitudinal

/-! Components of the adjoint differential operators and their images
under the longitudinal test transform. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {f g : Plane → ℝ} {Φ : Plane → Vec} {S : ℝ}

def Nice (Φ : Plane → Vec) : Prop := ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ
def part (Φ : Plane → Vec) (i : Fin 2) (z : Plane) := Φ z i
def vector (f g : Plane → ℝ) (z : Plane) : Vec := !₂[f z,g z]

theorem Nice.comp (h : Nice Φ) (i : Fin 2) : Smooth (Cartesian.part Φ i) := by
  let π := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  exact ⟨π.contDiff.comp h.1,h.2.comp_left (g := π) (map_zero _)⟩

theorem nice_vec (a : Smooth f) (b : Smooth g) : Nice (vector f g) := by
  constructor
  · apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact a.1
    exact b.1
  apply HasCompactSupport.of_support_subset_isCompact (a.2.isCompact.union b.2.isCompact)
  intro z hz
  by_contra e
  apply hz
  have p := image_eq_zero_of_notMem_tsupport (show z ∉ tsupport f from fun i => e (Or.inl i))
  have q := image_eq_zero_of_notMem_tsupport (show z ∉ tsupport g from fun i => e (Or.inr i))
  ext i
  fin_cases i
  · exact p
  exact q

theorem vector_parts (Φ : Plane → Vec) : vector (part Φ 0) (part Φ 1) = Φ := by
  ext _ i; fin_cases i <;> rfl

theorem nice_parts (a : Smooth (part Φ 0)) (b : Smooth (part Φ 1)) : Nice Φ :=
  vector_parts Φ ▸ nice_vec a b

theorem Nice.d (h : Nice Φ) (v : Plane) : Nice (fun z => fderiv ℝ Φ z v) :=
  ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const,h.2.fderiv_apply ℝ v⟩

theorem Nice.r (h : Nice Φ) : Nice (dr Φ) := h.d _
theorem Nice.y (h : Nice Φ) : Nice (dy Φ) := h.d _

theorem Nice.coord_d (h : Nice Φ) (v : Plane) (i : Fin 2) (z : Plane) :
    fderiv ℝ (part Φ i) z v = fderiv ℝ Φ z v i := by
  let π := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  have e : fderiv ℝ (part Φ i) z = π.comp (fderiv ℝ Φ z) :=
    (π.hasFDerivAt.comp z (h.1.differentiable (by simp) z).hasFDerivAt).fderiv
  rw [e]; rfl

theorem Nice.cr (h : Nice Φ) (i : Fin 2) : part (dr Φ) i = dr (part Φ i) :=
  funext fun z => (h.coord_d _ i z).symm
theorem Nice.cy (h : Nice Φ) (i : Fin 2) : part (dy Φ) i = dy (part Φ i) :=
  funext fun z => (h.coord_d _ i z).symm

def adv (σ ν : ℝ) (f : Plane → ℝ) (z : Plane) :=
  ((-z.1)*dr f z + shiftY (dy f) z) + σ*f z + ν*(dr (dr f) z+dy (dy f) z)

def bg (S : ℝ) (x : ℝ) := F (x/δ S)
def gradB (S : ℝ) (x : ℝ) := deriv F (x/δ S)/δ S
def crossY (S : ℝ) (f : Plane → ℝ) (z : Plane) := -bg S z.1*dy f z
def crossX (S σ : ℝ) (f g : Plane → ℝ) (z : Plane) :=
  crossY S f z + (σ*gradB S z.1)*g z

theorem add_s (a : Smooth f) (b : Smooth g) : Smooth (fun z => f z+g z) :=
  ⟨a.1.add b.1,a.2.add b.2⟩
theorem mul_s (a : Smooth f) {w : ℝ → ℝ} (b : ContDiff ℝ ∞ w) :
    Smooth (fun z => w z.1*f z) := ⟨(b.comp contDiff_fst).mul a.1,a.2.mul_left⟩
theorem bg_s (S : ℝ) : ContDiff ℝ ∞ (bg S) := Wave.F_smooth.comp (contDiff_id.div_const _)
theorem gradB_s (S : ℝ) : ContDiff ℝ ∞ (gradB S) :=
  (((contDiff_infty_iff_deriv.mp Wave.F_smooth).2).comp (contDiff_id.div_const _)).div_const _
theorem adv_s (a : Smooth f) (σ ν : ℝ) : Smooth (adv σ ν f) :=
  add_s (add_s (add_s (mul_s a.r contDiff_id.neg) (sy a.y))
    (mul_s a (contDiff_const (c := σ)))) (mul_s (add_s a.r.r a.y.y) (contDiff_const (c := ν)))
theorem cy_s (a : Smooth f) (S : ℝ) : Smooth (crossY S f) := mul_s a.y (bg_s S).neg
theorem cx_s (a : Smooth f) (b : Smooth g) (S σ : ℝ) : Smooth (crossX S σ f g) :=
  add_s (cy_s a S) (mul_s b ((contDiff_const (c := σ)).mul (gradB_s S)))

theorem Nice.stretch_parts (h : Nice Φ) (σ ν : ℝ) :
    part (stretch σ ν Φ) 0 = adv (-σ) ν (part Φ 0) ∧
    part (stretch σ ν Φ) 1 = adv σ ν (part Φ 1) := by
  have e (i : Fin 2) (z : Plane) :
      part (stretch σ ν Φ) i z =
        (-z.1)*part (dr Φ) i z + z.2*part (dy Φ) i z +
        σ*(!₂[-Φ z 0,Φ z 1] : Vec) i +
        ν*(part (dr (dr Φ)) i z + part (dy (dy Φ)) i z) := rfl
  constructor
  · funext z
    rw [e,h.r.cr,h.y.cy,h.cr,h.cy]
    change _ + σ*(-Φ z 0)+_ = _
    unfold adv shiftY part; ring
  funext z
  rw [e,h.r.cr,h.y.cy,h.cr,h.cy]
  rfl

theorem Nice.tension_parts (h : Nice Φ) (S σ : ℝ) :
    part (tension S σ Φ) 0 = crossX S σ (part Φ 0) (part Φ 1) ∧
    part (tension S σ Φ) 1 = crossY S (part Φ 1) := by
  constructor
  · funext z
    change -bg S z.1 * part (dy Φ) 0 z + (σ*deriv F (z.1/δ S)/δ S)*Φ z 1 = _
    rw [h.cy,crossX,crossY,gradB,mul_div_assoc]; rfl
  funext z
  change -bg S z.1 * part (dy Φ) 1 z + 0 = _
  rw [add_zero,h.cy]; rfl

theorem Nice.st (h : Nice Φ) (σ ν : ℝ) : Nice (stretch σ ν Φ) := by
  apply nice_parts
  · rw [(h.stretch_parts σ ν).1]; exact adv_s (h.comp _) _ _
  rw [(h.stretch_parts σ ν).2]; exact adv_s (h.comp _) _ _

theorem Nice.te (h : Nice Φ) (S σ : ℝ) : Nice (tension S σ Φ) := by
  apply nice_parts
  · rw [(h.tension_parts S σ).1]; exact cx_s (h.comp _) (h.comp _) _ _
  rw [(h.tension_parts S σ).2]; exact cy_s (h.comp _) _

def flowTest (b σ ν : ℝ) (v : ℝ → ℂ) (x : ℝ) :=
  Wave.transport v x + σ*v x - ν*Wave.L b v x

theorem delta_sq (hs : 0 < S) : (δ S:ℂ)^2 = (1:ℂ)/S := by
  rw [← Complex.ofReal_pow,δ,inv_pow,Real.sq_sqrt hs.le,Complex.ofReal_inv,one_div]

theorem proj_adv (hs : 0 < S) (h : Smooth f) (k t σ ν x : ℝ) :
    proj S k t (adv σ (ν/S) f) x =
    flowTest (Wave.κ S k t) σ ν (proj S k t f) x + changeTest S k t f x := by
  have a : Smooth (fun z => -z.1*dr f z) := mul_s h.r contDiff_id.neg
  have b := sy h.y
  have c := mul_s h (contDiff_const (c := σ))
  have d := mul_s (add_s h.r.r h.y.y) (contDiff_const (c := ν/S))
  unfold adv
  rw [proj_add (add_s (add_s a b) c) d,proj_add (add_s a b) c,proj_add a b,
    proj_mul (fun x => -x),proj_y_shift h,proj_mul (fun _ => σ),proj_mul (fun _ => ν/S),
    proj_add h.r.r h.y.y,proj_y h.y,proj_y h,flowTest,Wave.transport,Wave.L,
    proj_dx h,proj_dxx h,Wave.κ]
  simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_div,mul_pow,delta_sq hs]
  linear_combination ((ν:ℂ) / S * (Wave.K k t:ℂ)^2 * proj S k t f x) * Complex.I_sq

theorem proj_crossY (hs : 0 < S) (h : Smooth f) (k t x : ℝ) :
    proj S k t (crossY S f) x = Complex.I*Wave.K k t*Wave.mulF (proj S k t f) x := by
  have a : 0 < δ S := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  unfold crossY
  rw [proj_mul (fun r => -bg S r),proj_y h,bg,mul_div_cancel_left₀ _ a.ne',Wave.mulF]
  push_cast; ring

theorem proj_crossX (hs : 0 < S) (h : Smooth f) (p : Smooth g) (k t σ x : ℝ) :
    proj S k t (crossX S σ f g) x = Complex.I*Wave.K k t*Wave.mulF (proj S k t f) x +
      σ*(Complex.ofReal (deriv F x)/δ S)*proj S k t g x := by
  have a : 0 < δ S := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  unfold crossX
  rw [proj_add (cy_s h S) (mul_s p ((contDiff_const (c := σ)).mul (gradB_s S))),
    proj_crossY hs h,proj_mul (fun r => σ*gradB S r),gradB,mul_div_cancel_left₀ _ a.ne']
  push_cast; rfl

end Stagnation.Cartesian
