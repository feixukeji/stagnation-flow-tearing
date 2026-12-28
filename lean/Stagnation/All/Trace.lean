import Stagnation.All.Box

/-! Two samples of the local square mean. One is used as close to
the origin as necessary, the other detects the profile component. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
noncomputable section
namespace Stagnation.All
variable {D M ε S K T s b l : ℝ}

structure Control (D : ℝ) : Prop where
  one : 1 ≤ D
  deriv : ∀ s (a : H1),
    ‖H1.d a‖^2 ≤ D*(remSq s a + ‖trace a‖^2 + ‖amplitude s a‖^2)
  near : ∀ s (a : H1), ∀ x ≥ 0,
    ‖H1.f a x - (amplitude s a * G (r s*x) + trace a)‖^2 ≤
      x*D*(remSq s a + ‖trace a‖^2)

theorem controls : ∃ D, Control D := by
  obtain ⟨D,hD,e⟩ := coordinates
  exact ⟨D,hD,fun s a => (e s a).1,fun s a => (e s a).2⟩

theorem Control.pos (d : Control D) : 0 < D := one_pos.trans_le d.one

theorem three {u v w : ℝ} : (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
  linarith only [sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (u-w)]

theorem triangle3 (a b c : ℂ) :
    ‖a‖^2 ≤ 3*(‖b‖^2+‖c‖^2+‖b-(c+a)‖^2) := by
  have h : ‖a‖ ≤ ‖b‖ + ‖c‖ + ‖b-(c+a)‖ := by
    have v := norm_sub_le (b-c) (b-(c+a))
    rw [show b-c-(b-(c+a)) = a by abel] at v
    linarith only [v,norm_sub_le b c]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans three

theorem Control.trace_estimate (d : Control D) (hb : b ∈ Ioc (0:ℝ) 1)
    (hl : l ∈ Ioc (0:ℝ) b) (he : ε ∈ Ioc (0:ℝ) 1) (S K s : ℝ) (x : Tear) :
    ‖trace x.1‖^2 / b ≤
      (3/ε)*penalty b l x.1 + (3*ε*D)*size S K s b x := by
  have p := hb.1
  have q := hl.1
  have z := he.1
  have dp := d.pos
  obtain ⟨y,hy,h⟩ := cut_sample x.1 (le_refl 0) (mul_pos z q)
    (mul_le_of_le_one_left q.le he.2)
  have yp := hy.1
  have yb := hy.2.trans (mul_le_mul_of_nonneg_left hl.2 z.le)
  rw [sub_zero,penalty_eq p q] at h
  have v : ‖H1.f x.1 y‖^2 ≤ b*penalty b l x.1/ε := by
    rw [le_div_iff₀ z]
    apply le_of_mul_le_mul_left _ q; linarith only [h]
  have f : ‖amplitude s x.1 * G (r s*y)‖^2 ≤ ε*b^2*‖amplitude s x.1‖^2 := by
    have g := (G_small (mul_nonneg (r_pos s).le yp)).trans
      ((mul_le_of_le_one_left yp (r_le s)).trans yb)
    have n : 0 ≤ G (r s*y) := by
      rcases yp.eq_or_lt with e|e
      · simp [← e]
      exact (G_pos (mul_pos (r_pos s) e)).le
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg n,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (pow_le_pow_left₀ n g 2).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith [he.2]) (sq_nonneg _))
  have c : ‖trace x.1‖^2 ≤ ‖trace x.1‖^2/b :=
    (le_div_iff₀ p).mpr (mul_le_of_le_one_right (sq_nonneg _) hb.2)
  have t := (d.near s x.1 y yp).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right yb dp.le) (add_le_add (bulk_ge S K s x) c)
      (add_nonneg (remSq_nn _ _) (sq_nonneg _)) (by positivity))
  have i := mul_le_mul_of_nonneg_right d.one
    (show 0 ≤ ε*b^2*‖amplitude s x.1‖^2 by positivity)
  rw [div_le_iff₀ p,size]
  rw [div_eq_mul_inv] at v
  rw [div_eq_mul_inv 3]
  linarith only [triangle3 (trace x.1) (H1.f x.1 y) (amplitude s x.1 * G (r s*y)),v,f,t,i]

theorem Control.amp_sample (d : Control D) (e : s ∈ Icc 0 (clock T))
    (hl : l ∈ Ioc (0:ℝ) 1) (a : H1) :
    l * ‖amplitude s a‖^2 ≤ 108*Real.exp T^2 *
      (2*penalty l l a + ‖trace a‖^2/l + D*(remSq s a + ‖trace a‖^2)) := by
  have p := hl.1
  have dp := d.pos
  obtain ⟨y,hy,h⟩ := cut_sample a (half_pos p).le (half_lt_self p) le_rfl
  rw [penalty_eq p p] at h
  have v : ‖H1.f a y‖^2 ≤ 2*l*penalty l l a := by
    apply le_of_mul_le_mul_left _ p; linarith only [h]
  have yp := (half_pos p).trans_le hy.1
  have m := mul_pos (r_pos s) yp
  have n := (mul_le_of_le_one_left yp.le (r_le s)).trans (hy.2.trans hl.2)
  have g : l ≤ 6*Real.exp T*G (r s*y) := by
    have i : r s*y ≤ 3*G (r s*y) := (G_lower m.le).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (G_pos m).le)
    linarith only [mul_le_mul_of_nonneg_left i (Real.exp_pos T).le,
      mul_le_mul_of_nonneg_right (r_floor e) yp.le,hy.1]
  have i := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le g 2) (sq_nonneg ‖amplitude s a‖)
  have u := triangle3 (amplitude s a * G (r s*y)) (H1.f a y) (trace a)
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,add_comm (trace a)] at u
  have t := (d.near s a y yp.le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy.2 dp.le)
      (add_nonneg (remSq_nn _ _) (sq_nonneg _)))
  have r1 := mul_le_mul_of_nonneg_left (show ‖amplitude s a‖^2 * G (r s*y)^2 ≤
      3*(2*l*penalty l l a + ‖trace a‖^2 + l*D*(remSq s a + ‖trace a‖^2))
      by linarith only [u,v,t]) (sq_nonneg (Real.exp T))
  apply le_of_mul_le_mul_left _ p
  linarith only [r1,i,congrArg (fun z => Real.exp T^2*z)
    (div_mul_cancel₀ (‖trace a‖^2) p.ne')]

def Supported (S K s b l : ℝ) := l = b ∨ b ≤ c S K s

theorem Control.amp (d : Control D) (e : s ∈ Icc 0 (clock T))
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : 0 < l) (j : Supported S K s b l) (x : Tear) :
    b * ‖amplitude s x.1‖^2 ≤ 108*Real.exp T^2*(D+2) *
      (bulk S K s x + ‖trace x.1‖^2/b + penalty b l x.1) := by
  have h := d.one
  have bp := hb.1
  have p := penalty_nn bp hl x.1
  have n := bulk_nn S K s x
  have u : ‖trace x.1‖^2 ≤ ‖trace x.1‖^2/b :=
    (le_div_iff₀ bp).mpr (mul_le_of_le_one_right (sq_nonneg _) hb.2)
  have f := mul_le_mul_of_nonneg_left (add_le_add (bulk_ge S K s x) u) d.pos.le
  rw [mul_assoc (108*Real.exp T^2)]
  rcases j with rfl|j
  · refine (d.amp_sample e hb x.1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [f,n,p,u,sq_nonneg ‖trace x.1‖,mul_nonneg d.pos.le p]
  have v : b*penalty 1 1 x.1 ≤ bulk S K s x := by
    simp only [penalty,one_mul,div_one]
    exact (mul_le_mul j (cut_le 1 _) (sq_nonneg _) (sq_nonneg _)).trans
      ((le_add_of_nonneg_left (remSq_nn _ _)).trans
        (le_add_of_nonneg_right (en_nonneg (sq_nonneg _) _)))
  have i := d.amp_sample e (show (1:ℝ) ∈ Ioc 0 1 from ⟨one_pos,le_rfl⟩) x.1
  rw [one_mul,div_one] at i
  refine (mul_le_mul_of_nonneg_left i bp.le).trans ?_
  rw [mul_left_comm b]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have z := mul_le_of_le_one_left (sq_nonneg ‖trace x.1‖) hb.2
  have r := mul_le_of_le_one_left (mul_nonneg d.pos.le
    (add_nonneg (remSq_nn s x.1) (sq_nonneg ‖trace x.1‖))) hb.2
  linarith only [r,f,v,z,u,sq_nonneg ‖trace x.1‖,p,mul_nonneg d.pos.le p]

end Stagnation.All
