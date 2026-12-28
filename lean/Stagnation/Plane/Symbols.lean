import Stagnation.Plane.Pair

/-! Scalar identities for the adjoint wave equations. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Wave
noncomputable section
namespace Stagnation.Cartesian
variable {φ ψ : ℝ → ℂ} {b S k t : ℝ}

def byTest (K : ℝ) (φ : ℝ → ℂ) (x : ℝ) := Complex.I*K*mulF φ x
def bxTest (d K σ : ℝ) (φ ψ : ℝ → ℂ) (x : ℝ) :=
  byTest K φ x + σ*(Complex.ofReal (deriv F x)/d)*ψ x

theorem flow_der (h : Good ψ) (b σ ν x : ℝ) :
    deriv (flowTest b σ ν ψ) x = -(2*deriv ψ x + x*deriv (deriv ψ) x) +
      σ*deriv ψ x - ν * L b (deriv ψ) x := by
  have d := (((h.der x).fun_add ((hasDerivAt_id' x).ofReal_comp.fun_mul (h.dd.der x))).fun_neg.fun_add
    ((h.der x).const_mul (σ:ℂ))).fun_sub
      ((((h.der x).const_mul ((b:ℂ)^2)).fun_sub (h.dd.dd.der x)).const_mul (ν:ℂ))
  exact d.deriv.trans (by unfold L; push_cast; ring)

theorem by_der (h : Good ψ) (K x : ℝ) :
    deriv (byTest K ψ) x =
      Complex.I*K*(Complex.ofReal (deriv F x)*ψ x + F x*deriv ψ x) :=
  (((F_cast_der x).fun_mul (h.der x)).const_mul _).deriv

theorem good_flow (p : Good φ) (b σ ν : ℝ) : Good (flowTest b σ ν φ) := by
  have h := good_lin p.adv p 1 σ
  have g := good_lin h (p.lap b) 1 (-ν)
  unfold flowTest
  simpa only [one_mul,neg_mul,sub_eq_add_neg] using g

theorem good_by (p : Good φ) (K : ℝ) : Good (byTest K φ) :=
  ⟨contDiff_const.mul p.mag.1,p.mag.2.mul_left⟩

theorem good_bx (p : Good φ) (q : Good ψ) (d K σ : ℝ) : Good (bxTest d K σ φ ψ) := by
  have h := (contDiff_infty_iff_deriv.mp F_smooth).2
  have a : ContDiff ℝ ∞ (fun x => (σ:ℂ)*(Complex.ofReal (deriv F x)/d)) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp h).div_const _)
  exact ⟨(good_by p K).1.add (a.mul q.1),(good_by p K).2.add q.2.mul_left⟩

theorem induction_flow (p : Good φ) (q : Good ψ) (b x : ℝ) :
    bt b (flowTest b (-1) 1 φ) (flowTest b 1 1 ψ) x =
      (transport (bt b φ ψ) - L b (bt b φ ψ)) x + (-Complex.I*b)*φ x := by
  have d : deriv (bt b φ ψ) = bt b (deriv φ) (deriv ψ) :=
    funext fun y => (((p.der y).const_mul (Complex.I*b)).fun_add (q.dd.der y)).deriv
  have e : deriv (bt b (deriv φ) (deriv ψ)) x = bt b (deriv (deriv φ)) (deriv (deriv ψ)) x :=
    (((p.dd.der x).const_mul (Complex.I*b)).fun_add (q.dd.dd.der x)).deriv
  rw [bt,flow_der q,Pi.sub_apply,transport,L,L,d,e]
  simp only [flowTest,transport,L,bt,Complex.ofReal_neg,Complex.ofReal_one]; ring

theorem induction_cross (q : Good ψ) {d : ℝ} (hd : 0 < d) (K x : ℝ) :
    vt (d*K) (bxTest d K (-1) φ ψ) (byTest K ψ) x =
      K * mulF (bt (d*K) φ ψ) x := by
  rw [vt,by_der q,bxTest,byTest,mulF,mulF,bt]
  have p := Complex.ofReal_ne_zero.mpr hd.ne'
  push_cast
  field_simp
  linear_combination -(K:ℂ)*(Complex.ofReal (deriv F x)*ψ x + F x*deriv ψ x)*Complex.I_sq

def Diverges (b : ℝ) (φ ψ : ℝ → ℂ) : Prop :=
  ∀ x, deriv φ x = Complex.I*b*ψ x

theorem Diverges.second (d : Diverges b φ ψ) (q : Good ψ) (x : ℝ) :
    deriv (deriv φ) x = Complex.I*b*deriv ψ x := by
  rw [funext d]; exact ((q.der x).const_mul _).deriv

theorem Diverges.third (d : Diverges b φ ψ) (q : Good ψ) (x : ℝ) :
    deriv (deriv (deriv φ)) x = Complex.I*b*deriv (deriv ψ) x := by
  rw [funext (d.second q)]; exact ((q.dd.der x).const_mul _).deriv

theorem Diverges.fourth (d : Diverges b φ ψ) (q : Good ψ) (x : ℝ) :
    deriv (deriv (deriv (deriv φ))) x = Complex.I*b*deriv (deriv (deriv ψ)) x := by
  rw [funext (d.third q)]; exact ((q.dd.dd.der x).const_mul _).deriv

theorem Diverges.pair (d : Diverges b φ ψ) (q : Good ψ) (b' x : ℝ) :
    b*vt b' φ ψ x = L b' φ x + ((b:ℂ)*b'-(b':ℂ)^2)*φ x := by
  rw [vt,L,d.second q]; ring

theorem Diverges.flow (d : Diverges b φ ψ) (p : Good φ) (q : Good ψ) (P x : ℝ) :
    b*vt b (flowTest b 1 P φ) (flowTest b (-1) P ψ) x =
      L b (transport φ) x - P*L b (L b φ) x + (b:ℂ)^2*φ x := by
  have a : deriv (deriv (transport φ)) x =
      -(3*deriv (deriv φ) x + x*deriv (deriv (deriv φ)) x) := by
    rw [p.adv_der]
    have e := (((p.dd.der x).const_mul (2:ℂ)).fun_add
      ((hasDerivAt_id' x).ofReal_comp.fun_mul (p.dd.dd.der x))).fun_neg
    unfold gen
    push_cast
    rw [e.deriv]; push_cast; ring
  have l : deriv (deriv (L b φ)) x =
      (b:ℂ)^2*deriv (deriv φ) x - deriv (deriv (deriv (deriv φ))) x := by
    have h : deriv (L b φ) = L b (deriv φ) := funext fun z =>
      (((p.der z).const_mul ((b:ℂ)^2)).fun_sub (p.dd.dd.der z)).deriv
    rw [h]
    exact (((p.dd.der x).const_mul ((b:ℂ)^2)).fun_sub (p.dd.dd.dd.der x)).deriv
  rw [vt,flow_der q]
  conv_rhs => lhs; lhs; unfold L; rw [a]
  conv_rhs => lhs; rhs; rhs; rw [L,l]
  simp only [flowTest,transport,L,d.fourth q,d.third q,d.second q,Complex.ofReal_one,Complex.ofReal_neg]
  ring

theorem Diverges.cross {r K : ℝ} (d : Diverges (r*K) φ ψ) (p : Good φ) (q : Good ψ)
    (hr : 0 < r) (x : ℝ) :
    (↑(r*K):ℂ)*bt (r*K) (bxTest r K 1 φ ψ) (byTest K ψ) x =
      -(K:ℂ)*force (r*K) φ x := by
  rw [bt,by_der q,bxTest,byTest,mulF,force_eq p,mag_der p.dd]
  simp only [d.second q,d x]
  have a := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp
  linear_combination (r:ℂ)*K^3*F x*φ x*Complex.I_sq

end Stagnation.Cartesian
