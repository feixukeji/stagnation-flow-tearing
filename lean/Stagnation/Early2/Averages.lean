import Stagnation.Early2.Flat

/-! Neutral-line averages of flux, field times velocity, and magnetic
stress. All bounds are uniform on the full short interval. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Early2
variable {k s ε M m : ℝ} {x : Tear}

theorem root_bound {z : ℝ} (p : 0 < k) (h : 0 ≤ z) :
    √z ≤ k*(1+z/k^2) := by
  apply le_of_mul_le_mul_left _ p
  rw [show k*(k*(1+z/k^2)) = k^2+z by field_simp]
  nlinarith [sq_nonneg (k-√z),Real.sq_sqrt h]

theorem linear_poly {z : ℝ} (p : 0 < k) (h : 0 ≤ z) :
    1+z/k^2 ≤ (1+z/k^2)^2 := by nlinarith [show 0 ≤ z/k^2 by positivity]

namespace Flat
variable (f : Flat k s M ε x)
include f

theorem near (p : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    ‖H1.f (rest s x.1) z-trace x.1‖ ≤ ε*(1+z/k^2) := by
  rw [← rest_trace s]
  refine (H1.f_sub_zero_le _ hz).trans ((mul_le_mul_of_nonneg_right (root_bound p hz)
    (norm_nonneg _)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right f.der (show 0 ≤ 1+z/k^2 by positivity)]

theorem flux_average (h : Narrow k m) :
    ‖mean m (val Wave.Even x.1) - trace x.1‖ ≤ 64*ε := by
  have e := f.eps.1
  have p := h.pos
  refine le_trans (h.average (by positivity : 0 ≤ 2*ε) ?_) (le_of_eq (by ring))
  filter_upwards [H1.ae_eq x.1,ae_μp_pos] with z a hz
  change ‖H1.toL2 x.1 z - _‖ ≤ _
  rw [a]
  have w := f.near p hz.le
  rw [rest,H1.f_sub,H1.f_smul,shape_f _ hz.le,sub_right_comm] at w
  have g : ‖amplitude s x.1 * G (r s*z)‖ ≤ ε*(z/k^2) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (G_pos (mul_pos (r_pos _) hz)).le]
    refine (mul_le_mul_of_nonneg_left ((G_small (mul_pos (r_pos s) hz).le).trans
      (mul_le_of_le_one_left hz.le (r_le _))) (norm_nonneg _)).trans ?_
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right f.amp hz.le]
  linarith only [norm_le_norm_sub_add (H1.f x.1 z - trace x.1)
    (amplitude s x.1 * G (r s*z)),w,g,e,
    mul_le_mul_of_nonneg_left (linear_poly p hz.le) e.le]

theorem velocity_average (h : Narrow k m) :
    ‖mean m (field s (val H10 x.2))‖ ≤ 32*(β*k^2*ε) := by
  have e := f.eps.1
  have b := β_pos
  have p := h.pos
  rw [← sub_zero (mean _ _)]
  apply h.average (by positivity)
  filter_upwards [field_value s (val H10 x.2),H1.ae_eq x.2,ae_μp_pos] with z a i hz
  change val H10 x.2 z = H1.f x.2 z at i
  rw [sub_zero,a,i,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have g := H1.f_sub_zero_le x.2 hz.le
  rw [mem_H10.mp x.2.2,sub_zero] at g
  have u : ‖H1.f x.2 z‖ ≤ ε*(1+z/k^2) := by
    refine g.trans ((mul_le_mul_of_nonneg_right (root_bound p hz.le) (norm_nonneg _)).trans ?_)
    change k*(1+z/k^2)*‖dx H10 x.2‖ ≤ _
    linarith only [mul_le_mul_of_nonneg_right f.vel (show 0 ≤ 1+z/k^2 by positivity)]
  refine (mul_le_mul (field_near s hz) u (norm_nonneg _) (by positivity)).trans ?_
  have l : z ≤ k^2*(1+z/k^2) := by rw [mul_add,mul_div_cancel₀ _ (by positivity)]; linarith [sq_nonneg k]
  linarith only [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ β*ε*(1+z/k^2))]

theorem slope_average (h : Narrow k m) :
    ‖mean m (slope s (H1.toL2 (rest s x.1))) - β*r s*trace x.1‖ ≤
      32*(β*(10+4*M)*ε) := by
  have e := f.eps.1
  have b := β_pos
  have p := h.pos
  have g := one_pos.trans_le f.bound
  have v := r_pos s
  apply h.average (by positivity)
  rw [← Comoving.B_slope]
  filter_upwards [mulL_ae (B_C1 s).bm' (H1.toL2 (rest s x.1)),H1.ae_eq (rest s x.1),
    ae_μp_pos] with z a i hz
  have q := mul_pos v hz
  have j : |Bx s z| ≤ β*10 := by
    rw [Bx_eq,abs_mul,abs_of_pos (mul_pos b v)]
    have l : |deriv G (r s*z)| ≤ 10 := le_trans (le_mul_of_one_le_left (abs_nonneg _)
      (show 1 ≤ (r s*z)^2+2 by nlinarith)) (dG_bound q.le)
    exact mul_le_mul (mul_le_of_le_one_right b.le (r_le _)) l (abs_nonneg _) b.le
  have k1 : k ≤ 1 := f.small.trans f.eps.2
  have j' : |Bx s z - β*r s| ≤ β*4*ε*(1+z/k^2) := by
    rw [Bx_eq,dG_eq,show β*r s*(1-r s*z*G (r s*z))-β*r s =
        -(β*r s^2*z*G (r s*z)) by ring,abs_neg,abs_of_pos (by have := G_pos q; positivity)]
    have l : z ≤ ε*(1+z/k^2) := by
      have t := mul_le_mul_of_nonneg_right ((show k^2 ≤ k by nlinarith).trans f.small)
        (show 0 ≤ 1+z/k^2 by positivity)
      rw [mul_add (k^2),mul_div_cancel₀ _ (by positivity)] at t
      linarith [sq_nonneg k]
    have u := mul_le_mul (mul_le_of_le_one_right b.le
      (pow_le_one₀ v.le (r_le s) (n := 2))) l hz.le b.le
    exact (mul_le_mul u ((le_abs_self _).trans (G_le_four q)) (G_pos q).le
      (by positivity)).trans_eq (by ring)
  rw [a,i,show (Bx s z:ℂ)*H1.f (rest s x.1) z - β*r s*trace x.1 =
    (Bx s z:ℂ)*(H1.f (rest s x.1) z - trace x.1) +
    ((Bx s z-β*r s:ℝ):ℂ)*trace x.1 by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul j (f.near p hz.le) (norm_nonneg _) (by positivity))
    (mul_le_mul j' f.tr (norm_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (linear_poly p hz.le)
    (by positivity : 0 ≤ β*(10+4*M)*ε)]

theorem inner_wr (h : Narrow k m) :
    ‖⟪H1.d (E m),wr s x.1⟫_ℂ - β*r s*trace x.1‖ ≤
      (4*β + 32*β*(10+4*M))*ε := by
  have b := β_pos
  have p := h.pos
  have q := h.mp
  have m1 : ‖mean m (field s (H1.d (rest s x.1)))‖ ≤ 4*β*ε := by
    rw [mean,norm_mul,Complex.norm_real,Real.norm_of_nonneg q.le,← B_field,
      ← mulL_symm (B_C1 s).bm,B_field]
    refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h.field s) (norm_nonneg _))) q.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul h.hi f.der (by positivity) (by norm_num)) b.le]
  rw [E_dx q,inner_smul_left,map_neg,Complex.conj_ofReal,wr_rest s x.1,wr,inner_sub_right]
  have u := norm_sub_le (mean m (slope s (H1.toL2 (rest s x.1))) - β*r s*trace x.1)
    (mean m (field s (H1.d (rest s x.1))))
  refine le_trans (le_of_eq (congrArg (‖·‖) (by unfold mean; ring :
    _ = mean m (slope s (H1.toL2 (rest s x.1))) - β*r s*trace x.1 -
    mean m (field s (H1.d (rest s x.1)))))) ?_
  linarith only [u,f.slope_average h,m1]

end Flat
end Stagnation.Early2
