import Stagnation.Grow.Geometry

/-! Quantitative comparison of the projected energies with N. -/
open Set Filter Topology Tearing
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow

def amp (k d : ℝ) (R U : HH) := d*‖alpha k R U‖^2
def perp (k : ℝ) (R U : HH) := E k (complement k R U)
def sum (k d : ℝ) (R U : HH) := amp k d R U + perp k R U

variable {k d C c H : ℝ} {R : HH}

theorem amp_nn (hd : 0 < d) (k : ℝ) (R U : HH) : 0 ≤ amp k d R U :=
  mul_nonneg hd.le (sq_nonneg _)

theorem E_smul (k : ℝ) (a : ℂ) (U : HH) : E k (a • U) = ‖a‖^2 * E k U := by
  have e := N_smul k 1 a U
  rw [N,N,map_smul,norm_smul,mul_pow] at e
  linarith

theorem E_add (k : ℝ) (U V : HH) :
    E k (U+V) = E k U + 2*(pair k U V).re + E k V := by
  simpa using E_sub k U V (-1)

theorem N_split (hd : 0 < d) (k : ℝ) (R U : HH) :
    N k d U ≤ 2*(N k d (complement k R U) + ‖alpha k R U‖^2*N k d R) := by
  have a := N_add k hd (complement k R U) (alpha k R U • R)
  rw [N_smul,show complement k R U + alpha k R U • R = U from sub_add_cancel _ _] at a
  exact a

theorem pair_young (hd : 0 < d) (k : ℝ) (U V : HH) {a : ℝ} (ha : 0 < a) :
    2*|(pair k U V).re| ≤ a*N k d V + (4/a)*N k d U := by
  have n := N_nn k hd U
  have m := N_nn k hd V
  refine le_trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two) ?_
  apply le_of_sq_le_sq _ (by positivity)
  have t : a*(4/a) = 4 := mul_div_cancel₀ _ ha.ne'
  linarith only [sq_nonneg (a*N k d V-4/a*N k d U),pair_le k hd U V,
    congrArg (fun x => x*N k d U*N k d V) t]

structure Split (k d H : ℝ) (R : HH) : Prop where
  one : 1 ≤ H
  dp : 0 < d
  neg : E k R < 0
  size : N k d R ≤ H*d
  gap : d ≤ H*(-E k R)
  bounds : ∀ U, 0 ≤ perp k R U ∧
    N k d (complement k R U) ≤ H*perp k R U ∧
    sum k d R U ≤ H*N k d U ∧ N k d U ≤ H*sum k d R U ∧
    N k d U ≤ H*(amp k d R U + max (E k U) 0) ∧
    E k U ≤ H*perp k R U - amp k d R U/H

theorem alpha_bound (hd : 0 < d) (hc : 0 < c) (s : N k d R ≤ C*d)
    (r : c*d ≤ -E k R) (U : HH) : amp k d R U ≤ (4*C/c^2)*N k d U := by
  have ne := neg_pos.mp ((mul_pos hc hd).trans_le r)
  have a := r.trans (denominator ne)
  have m := pair_le k hd U (flip R)
  rw [flip_N] at m
  have z := norm_pos_iff.mpr (show pair k R (flip R) ≠ 0 from
    norm_pos_iff.mp ((mul_pos hc hd).trans_le a))
  have e : ‖alpha k R U‖^2*(c*d)^2 ≤ 4*N k d U*(C*d) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) a 2) (sq_nonneg ‖alpha k R U‖)) ?_
    rw [alpha,norm_div,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ z.ne')]
    exact m.trans (mul_le_mul_of_nonneg_left s (mul_nonneg (by norm_num) (N_nn k hd U)))
  rw [amp,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hd
  linarith only [e]

theorem make_split (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ H ≥ 1, ∀ {k d : ℝ}, 0 < d → ∀ R : HH, N k d R ≤ C*d → c*d ≤ -E k R →
      Split k d H R := by
  have cp := one_pos.trans_le hC
  let D := 3*C/c
  let A := 4*C/c^2
  let B := 2*C*(1+8*D)
  let L := 1 + (4/(c/(2*C)))*D
  have dp : 0 < D := by unfold D; positivity
  have ap : 0 < A := by unfold A; positivity
  have bp : 0 < B := by unfold B; positivity
  have lp : 0 < L := by unfold L; positivity
  let H := 1 + C + 2/c + 2*D + (A+2+2*C*A) + 2*C + 4*D + 2*D*B + L
  have he : 1 ≤ H ∧ C ≤ H ∧ 2/c ≤ H ∧ 2*D ≤ H ∧ A+2+2*C*A ≤ H ∧
      2*C ≤ H ∧ 4*D ≤ H ∧ 2*D*B+2*C ≤ H ∧ L ≤ H := by
    unfold H
    have : 0 ≤ 2/c := by positivity
    have : 0 ≤ C*A := by positivity
    have : 0 ≤ D*B := by positivity
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨hH,sc,ch,dh,ah,cm,dm,bm,lm⟩ := he
  have hp := one_pos.trans_le hH
  refine ⟨H,hH,fun {k d} hd R s r => ?_⟩
  have ne := neg_pos.mp ((mul_pos hc hd).trans_le r)
  have dr : d ≤ H * (-E k R) := by
    have t := (div_le_iff₀ hc).mp ch
    linarith [mul_le_mul_of_nonneg_left r hp.le,mul_le_mul_of_nonneg_right t hd.le]
  refine ⟨hH,hd,ne,s.trans (mul_le_mul_of_nonneg_right sc hd.le),dr,fun U => ?_⟩
  let Y := complement k R U
  let Z := alpha k R U • R
  let x := amp k d R U
  let y := perp k R U
  have nn := N_nn k hd U
  have xn : 0 ≤ x := amp_nn hd _ _ _
  obtain ⟨yn,q⟩ := complement_bound hd ne U
  change 0 ≤ y at yn
  have ny : N k d Y ≤ D*y := by
    apply le_of_mul_le_mul_left _ (mul_pos hc hd)
    calc
      _ ≤ -E k R * N k d Y := mul_le_mul_of_nonneg_right r (N_nn _ hd _)
      _ ≤ 3*N k d R * y := q
      _ ≤ 3*(C*d)*y := by gcongr
      _ = c*d*(D*y) := by unfold D; field_simp
  have nz : N k d Z ≤ C*x := by
    unfold Z x amp
    rw [N_smul]; linarith only [mul_le_mul_of_nonneg_left s (sq_nonneg ‖alpha k R U‖)]
  have ez : E k Z ≤ -c*x := by
    unfold Z x amp
    rw [E_smul]; linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg ‖alpha k R U‖)]
  have xa : x ≤ A*N k d U := alpha_bound hd hc s r U
  have ya : y ≤ 2*(N k d U + C*x) :=
    (abs_le.mp (E_abs k hd Y)).2.trans ((N_sub k hd U Z).trans (by linarith))
  have e : E k U = y + 2*(pair k Y Z).re + E k Z := by
    rw [show y = E k Y from rfl,← E_add,show Y+Z = U from sub_add_cancel _ _]
  have n : N k d U ≤ 2*(D*y+C*x) := (N_split hd k R U).trans (by
    rw [show _ * N k d R = N k d Z from (N_smul k d (alpha k R U) R).symm]
    exact mul_le_mul_of_nonneg_left (add_le_add ny nz) zero_le_two)
  refine ⟨yn,ny.trans (mul_le_mul_of_nonneg_right (by linarith) yn),?_,?_,?_,?_⟩
  · change x+y ≤ _
    linarith only [xa,ya,mul_le_mul_of_nonneg_left xa cp.le,mul_le_mul_of_nonneg_right ah nn]
  · change _ ≤ H*(x+y)
    linarith only [n,mul_le_mul_of_nonneg_right cm xn,mul_le_mul_of_nonneg_right dh yn]
  · have t := pair_young hd k Z Y (by positivity : 0 < 1/(2*D))
    rw [← pair_symm,Complex.conj_re,show 4/(1/(2*D)) = 8*D by field_simp; norm_num] at t
    have r : y ≤ 2*max (E k U) 0 + B*x := by
      have f := mul_le_mul_of_nonneg_left ny (by positivity : 0 ≤ 1/(2*D))
      rw [show 1/(2*D)*(D*y) = y/2 by field_simp] at f
      unfold B
      linarith only [(abs_le.mp (E_abs k hd Z)).1,e,le_max_left (E k U) 0,t,f,
        mul_le_mul_of_nonneg_left nz dp.le,nz,neg_le_abs (pair k Y Z).re]
    change _ ≤ H*(x+max (E k U) 0)
    linarith only [n,mul_le_mul_of_nonneg_left r dp.le,
      mul_le_mul_of_nonneg_right bm xn,mul_le_mul_of_nonneg_right dm (le_max_right (E k U) 0)]
  · have t := pair_young hd k Y Z (by positivity : 0 < c/(2*C))
    have f := mul_le_mul_of_nonneg_left nz (by positivity : 0 ≤ c/(2*C))
    rw [show c/(2*C)*(C*x) = c*x/2 by field_simp] at f
    have v : x/H ≤ c*x/2 := by
      rw [div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp ch) xn]
    change _ ≤ H*y-x/H
    unfold L at lm
    linarith only [e,t,f,v,ez,le_abs_self (pair k Y Z).re,mul_le_mul_of_nonneg_right lm yn,
      mul_le_mul_of_nonneg_left ny (by positivity : 0 ≤ 4/(c/(2*C)))]

end Stagnation.Grow
