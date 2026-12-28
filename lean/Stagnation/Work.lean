import Stagnation.FluxForm

/-! Upper bound on the energy production. This is the crude bound uniform in
frequency used to construct the direct integral, before the sharp estimates. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Comoving

def crude (S : ℝ) := 2 + 10*β*Real.sqrt S
def coupling (k t : ℝ) := r t^2 * (k*r t)

variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]
variable {P S k : ℝ}

theorem crude_pos (S : ℝ) : 0 < crude S := by have := β_pos; unfold crude; positivity

theorem r_le (t : ℝ) : r t ≤ 1 := by
  have a : 0 ≤ time t := div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (le_max_right _ _)))) (by norm_num)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr a)

theorem cross_bound (hs : 0 < S) (hk : 0 < k) (t : ℝ) (x : X) (y : Y) :
    coupling k t * (⟪dx X x,slope t (val Y y)⟫_ℂ).re ≤
    10*β*Real.sqrt S/2 * (‖dx X x‖^2 + c S k t * ‖val Y y‖^2) := by
  have b := β_pos
  have hr := r_pos t
  have d : 0 < δ S := by unfold δ; positivity
  have s : 0 < Real.sqrt S := by positivity
  let a := δ S*k*r t^2
  have ha : 0 < a := by unfold a; positivity
  have e : coupling k t * (β*r t*10) ≤ 10*β*Real.sqrt S*a := by
    unfold a δ coupling
    field_simp
    nlinarith [r_le t]
  have p : 0 ≤ coupling k t := by unfold coupling; positivity
  have l := (Complex.re_le_norm _).trans
    ((norm_inner_le_norm (𝕜 := ℂ) (dx X x) (slope t (val Y y))).trans
      (mul_le_mul_of_nonneg_left (slope_bound t (val Y y)) (norm_nonneg _)))
  refine (mul_le_mul_of_nonneg_left l p).trans ?_
  change _ ≤ 10*β*Real.sqrt S/2 * (_ + a^2*_)
  linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ ‖dx X x‖*‖val Y y‖),
    mul_nonneg (by positivity : 0 ≤ 10*β*Real.sqrt S/2)
      (sq_nonneg (‖dx X x‖-a*‖val Y y‖))]

def total (S k t : ℝ) (z : X × Y) := en (c S k t) z.1 + en (c S k t) z.2

theorem work_a (S k t : ℝ) (x : X) (y : Y) :
    form (c S k t) x (aPart X Y S k t (x,y)) - en (c S k t) x =
      -c S k t * en (c S k t) x +
        coupling k t * form (c S k t) x (flux X Y t y) := by
  change form _ x ((((1-c S k t:ℝ):ℂ) • x) + ((coupling k t:ℂ) • flux X Y t y)) - _ = _
  rw [form_add,form_smul,form_smul,form_self]
  ring

theorem work_g (hs : 0 < S) (hk : 0 < k) (P t : ℝ) (x : X) (y : Y) :
    form (c S k t) y (gPart X Y P S k t (x,y)) - P*en (c S k t) y =
      (-P*c S k t - 2*r t^2) * en (c S k t) y + 4*r t^2*c S k t * ‖val Y y‖^2 -
        coupling k t * (⟪y,force X Y S k t x⟫_ℂ).re := by
  let b := c S k t
  change form b y ((((P*(1-b)-2*r t^2:ℝ):ℂ) • y) + inverse Y b
    (((4*r t^2*b:ℝ):ℂ) • mass Y y - (coupling k t:ℂ) • force X Y S k t x)) - _ = _
  rw [form_add,form_smul,form_self,form_eq,inverse_eq Y (c_pos hs hk t),inner_sub_right,
    inner_smul_right,inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    mass_form,re_self]
  unfold b; ring

theorem work_bound (hX : H10 ≤ X) (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k)
    (t : ℝ) (x : X) (y : Y) :
    (form (c S k t) x (aPart X Y S k t (x,y)) - en (c S k t) x) +
    (form (c S k t) y (gPart X Y P S k t (x,y)) - P * en (c S k t) y) ≤
      crude S * total S k t (x,y) := by
  have z := (c_pos hs hk t).le
  have a := en_nonneg z x
  have b := en_nonneg z y
  have f : 4*r t^2*c S k t*‖val Y y‖^2 ≤ 4*r t^2*en (c S k t) y := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  have g : r t^2 ≤ 1 := by nlinarith [r_le t,r_pos t]
  have e := congrArg (coupling k t * ·) (magnetic_cross hX S k t x y)
  have c1 : coupling k t * (form (c S k t) x (flux X Y t y) -
      (⟪y,force X Y S k t x⟫_ℂ).re) ≤
      10*β*Real.sqrt S * (en (c S k t) x + en (c S k t) y) := by
    have l := cross_bound hs hk t x y
    have r' := cross_bound hs hk t y x
    have m := mul_nonneg (show 0 ≤ 10*β*Real.sqrt S by have := β_pos; positivity) (add_nonneg a b)
    unfold en at m ⊢
    linarith only [e,l,r',m]
  rw [work_a, work_g hs hk]
  simp only [crude,total]
  linarith only [a,b,c1,f,mul_nonneg z a,mul_nonneg (mul_nonneg hp z) b,
    mul_le_mul_of_nonneg_right g b]

end Stagnation.Comoving
