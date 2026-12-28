import Stagnation.All.Singular

/-! Weighted ground-state factorization. In transported coordinates the
potential satisfies qₛ = qₓₓ + 2 (Bₓ/B) qₓ. This identity cancels the
motion of the null direction even when the initial frequency tends to 0. -/
open Set Filter Topology Tearing MeasureTheory
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.All

def ell (s x : ℝ) := r s * logD (r s*x)

theorem ell_deriv (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ell s) (-(q s x + ell s x^2)) x := by
  refine (((logD_deriv (mul_pos (r_pos s) hx)).comp x
    ((hasDerivAt_id' x).const_mul (r s))).const_mul (r s)).congr_deriv ?_
  unfold ell q; ring

theorem ell_bound (s : ℝ) {x : ℝ} (hx : 0 < x) : |ell s x| ≤ 10/x := by
  have p := r_pos s
  rw [ell,abs_mul,abs_of_pos p]
  exact (mul_le_mul_of_nonneg_left (logD_bound (mul_pos p hx)) p.le).trans_eq (by field_simp)

theorem qx_deriv (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (qx s) (qdot s x - 2*ell s x*qx s x) x := by
  have p := r_pos s
  have y := mul_pos p hx
  refine (((Vx_d y).comp x ((hasDerivAt_id' x).const_mul (r s))).const_mul
    (r s^3)).congr_deriv ?_
  have e : V (r s*x) = 1 + r s*x*logD (r s*x) := if_neg y.ne'
  rw [qdot,ell,qx,Vx,zz,e]
  field_simp; ring

def groundM (s h l x : ℝ) := (h+l*q s x) * ell s x + l*qx s x/2
def groundN (s h l x : ℝ) := -(h+l*q s x)*(q s x+ell s x^2) + l*qdot s x/2

theorem ground_deriv (s h l : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (groundM s h l) (groundN s h l x) x := by
  have u := (((qC1 s).der x hx).const_mul l).const_add h
  refine ((u.fun_mul (ell_deriv s hx)).fun_add
    (((qx_deriv s hx).const_mul l).div_const 2)).congr_deriv ?_
  unfold groundN; ring

theorem groundN_cont (s h l : ℝ) : ContinuousOn (groundN s h l) (Ioi 0) := by
  have p : ContinuousOn (ell s) (Ioi 0) :=
    fun _ hx => (ell_deriv s hx).continuousAt.continuousWithinAt
  have c := (qC1 s).cont
  have d : Continuous (qdot s) := continuous_const.mul
    ((continuous_const.mul (V_cont.comp (continuous_const.mul continuous_id))).add
      (z_cont.comp (continuous_const.mul continuous_id)))
  exact ((continuousOn_const.add (continuousOn_const.mul c.continuousOn)).neg.mul
    (c.continuousOn.add (p.pow 2))).add ((continuousOn_const.mul d.continuousOn).div_const 2)

theorem groundM_bound (s h l : ℝ) {x : ℝ} (hx : 0 < x) :
    |groundM s h l x| ≤ (1+10*|h|+6700*|l|)*(1+1/x) := by
  have a : |h+l*q s x| ≤ |h|+|l| * 11 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (q_bound s hx) (abs_nonneg _)) _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have e := mul_le_mul a (ell_bound s hx) (abs_nonneg _) (by positivity)
  have g := mul_le_mul_of_nonneg_left (qx_bound s hx) (abs_nonneg l)
  rw [div_eq_mul_inv] at e
  rw [one_div]
  linarith only [e,g,abs_nonneg l,abs_nonneg h,show 0 ≤ x⁻¹ by positivity,
    show 0 ≤ |l| * x⁻¹ by positivity]

def free (s : ℝ) (a : H1) (x : ℝ) :=
  ‖H1.d a x‖^2 - q s x * ‖H1.f a x‖^2

def drift (s : ℝ) (a : H1) (x : ℝ) :=
  q s x * ‖H1.d a x‖^2 + qx s x * (H1.f a x * conj (H1.d a x)).re -
    ‖(q s x:ℂ) * H1.f a x‖^2 + qdot s x * ‖H1.f a x‖^2 / 2

theorem ground_point (s h l : ℝ) (a : H1) {x : ℝ} (hx : 0 < x)
    (p : 0 ≤ h+l*q s x) :
    db (groundM s h l) (groundN s h l) a x ≤ h*free s a x + l*drift s a x := by
  have e : ‖H1.d a x - (ell s x:ℂ)*H1.f a x‖^2 =
      ‖H1.d a x‖^2 + ell s x^2*‖H1.f a x‖^2 -
      2*ell s x*(H1.f a x * conj (H1.d a x)).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have k := mul_nonneg p (sq_nonneg ‖H1.d a x - (ell s x:ℂ)*H1.f a x‖)
  rw [e] at k
  rw [db,groundM,groundN,free,drift,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [k]

def Integrates (f : ℝ → ℝ) (a : ℝ) := Integrable f μp ∧ (∫ x, f x ∂μp) = a

namespace Integrates
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem add (h : Integrates f a) (i : Integrates g b) :
    Integrates (fun x => f x + g x) (a+b) :=
  ⟨h.1.add i.1,by rw [integral_add h.1 i.1,h.2,i.2]⟩

theorem sub (h : Integrates f a) (i : Integrates g b) :
    Integrates (fun x => f x - g x) (a-b) :=
  ⟨h.1.sub i.1,by rw [integral_sub h.1 i.1,h.2,i.2]⟩

theorem const_mul (h : Integrates f a) (c : ℝ) :
    Integrates (fun x => c*f x) (c*a) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

theorem div (h : Integrates f a) (c : ℝ) :
    Integrates (fun x => f x/c) (a/c) :=
  ⟨h.1.div_const _,by rw [integral_div,h.2]⟩

theorem sq {u : L2} {v : ℝ → ℂ} (h : ∀ᵐ x ∂μp, u x = v x) :
    Integrates (fun x => ‖v x‖^2) (‖u‖^2) := by
  refine ⟨((L2.memLp u).ae_eq h).norm.integrable_sq,?_⟩
  rw [L2.norm_sq]
  exact integral_congr_ae (h.mono fun _ e => by dsimp; rw [e])

theorem pairing (u v : L2) (h : ∀ᵐ x ∂μp, (v x * conj (u x)).re = f x) :
    Integrates f (⟪u,v⟫_ℂ).re := by
  have i := (L2.memLp v).integrable_mul (H1.memLp_conj (L2.memLp u))
  refine ⟨i.re.congr h,?_⟩
  rw [L2.inner_eq]
  refine Eq.trans ?_ (integral_re i)
  exact integral_congr_ae (h.mono fun _ e => e.symm)

end Integrates

theorem factor {s h l u v : ℝ} {a : H10} (p : ∀ x > 0, 0 ≤ h+l*q s x)
    (i : Integrates (free s a) u) (j : Integrates (drift s a) v) : 0 ≤ h*u+l*v := by
  have k := (i.const_mul h).add (j.const_mul l)
  rw [← k.2]
  exact singular_ibp (fun _ b => ground_deriv s h l b) (groundN_cont s h l)
    (by positivity : 0 < 1+10*|h|+6700*|l|) (fun _ b => groundM_bound s h l b)
    a k.1 (fun x b => ground_point s h l a b (p x b))

end Stagnation.All
