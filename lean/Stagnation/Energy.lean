import Stagnation.Average
/-! Physical energy in the transported variables. No factor from dilation
is included in en. In physical sheet coordinates the squared norm is
e^t en, with c = (κ e^(-t))². -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Comoving
variable {X : Submodule ℂ H1} [CompleteSpace X]
variable {b ν : ℝ}

def form (b : ℝ) (u v : X) :=
  (⟪dx X u,dx X v⟫_ℂ).re + b*(⟪val X u,val X v⟫_ℂ).re

def en (b : ℝ) (u : X) := ‖dx X u‖^2 + b*‖val X u‖^2

theorem en_nonneg (hb : 0 ≤ b) (u : X) : 0 ≤ en b u := by unfold en; positivity

theorem re_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    (⟪v,v⟫_ℂ).re = ‖v‖^2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖v‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem form_self (b : ℝ) (u : X) : form b u u = en b u := by
  rw [form,re_self,re_self]; rfl

theorem form_eq (b : ℝ) (u v : X) : form b u v = (⟪u,elliptic X b v⟫_ℂ).re := by
  rw [elliptic_form,Complex.add_re,Complex.re_ofReal_mul]; rfl

theorem form_add (b : ℝ) (u v w : X) : form b u (v+w) = form b u v + form b u w := by
  simp only [form,map_add,inner_add_right,Complex.add_re]; ring

theorem form_sub (b : ℝ) (u v w : X) : form b u (v-w) = form b u v - form b u w := by
  simp only [form,map_sub,inner_sub_right,Complex.sub_re]; ring

theorem form_smul (b a : ℝ) (u v : X) : form b u ((a:ℂ) • v) = a*form b u v := by
  simp only [form,map_smul,inner_smul_right,Complex.re_ofReal_mul]; ring

theorem form_real (b a : ℝ) (u v : X) : form b u (a • v) = a*form b u v :=
  form_smul b a u v

theorem inner_decomp (x y : X) :
    ⟪x,y⟫_ℂ = ⟪val X x,val X y⟫_ℂ + ⟪dx X x,dx X y⟫_ℂ := rfl

theorem mass_form (x y : X) :
    ⟪x,mass X y⟫_ℂ = ⟪val X x,val X y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (val X) x _

theorem cancellation {y w : X} (h : mass X w = ν • y) (z : X) :
    (⟪val X z,val X (w - ν • y)⟫_ℂ).re = ν * (⟪dx X z,dx X y⟫_ℂ).re := by
  have e := mass_form z w
  rw [h,show ν • y = (ν:ℂ) • y from rfl,inner_smul_right,inner_decomp] at e
  rw [map_sub,show ν • y = (ν:ℂ) • y from rfl,map_smul,inner_sub_right,inner_smul_right,
    ← e,mul_add,add_sub_cancel_left,Complex.re_ofReal_mul]

theorem dissipate {y w : X} (hn : 0 ≤ ν) (hb : 0 ≤ b) (h : mass X w = ν • y) :
    ν*en b y ≤ form b y w := by
  rcases hn.eq_or_lt with rfl|hn
  · have e : w = 0 := mass_inj X (by rw [h,zero_smul,map_zero])
    simp [e,form]
  have e := cancellation h (w-ν • y)
  rw [re_self,← inner_conj_symm,Complex.conj_re] at e
  have t : 0 ≤ (⟪dx X y,dx X (w-ν • y)⟫_ℂ).re :=
    nonneg_of_mul_nonneg_right (e.le.trans' (sq_nonneg _)) hn
  have m : 0 ≤ form b y (w-ν • y) := by
    rw [form,cancellation h,re_self]
    exact add_nonneg t (by positivity)
  rw [form_sub, form_real,form_self] at m
  exact sub_nonneg.mp m

theorem en_deriv {f : ℝ → X} {f' : X} {a : ℝ → ℝ} {a' t : ℝ}
    (df : HasDerivAt f f' t) (da : HasDerivAt a a' t) :
    HasDerivAt (fun t => en (a t) (f t))
      (2*form (a t) (f t) f' + a'*‖val X (f t)‖^2) t := by
  letI := InnerProductSpace.rclikeToReal ℂ L2
  have d : ∀ A : X →L[ℂ] L2, HasDerivAt (fun t => A (f t)) (A f') t := by
    intro A
    have h := hd_clm (hasDerivAt_const t A) df
    simp only [zero_apply,zero_add] at h; exact h
  have e := (d (dx X)).norm_sq.fun_add (da.fun_mul (d (val X)).norm_sq)
  refine e.congr_deriv ?_
  change 2*(⟪dx X (f t),dx X f'⟫_ℂ).re + (a'*‖val X (f t)‖^2 +
    a t*(2*(⟪val X (f t),val X f'⟫_ℂ).re)) = _
  unfold form; ring

theorem form_cont {Z : Type*} [TopologicalSpace Z]
    {a : Z → ℝ} {u v : Z → X} (ca : Continuous a) (cu : Continuous u) (cv : Continuous v) :
    Continuous (fun z => form (a z) (u z) (v z)) := by
  unfold form
  exact (Complex.continuous_re.comp (((dx X).continuous.comp cu).inner (𝕜 := ℂ)
    ((dx X).continuous.comp cv))).add (ca.mul (Complex.continuous_re.comp
      (((val X).continuous.comp cu).inner (𝕜 := ℂ) ((val X).continuous.comp cv))))

theorem en_cont {Z : Type*} [TopologicalSpace Z]
    {a : Z → ℝ} {u : Z → X} (ca : Continuous a) (cu : Continuous u) :
    Continuous (fun z => en (a z) (u z)) := by
  simp_rw [← form_self]; exact form_cont ca cu cu

end Stagnation.Comoving
