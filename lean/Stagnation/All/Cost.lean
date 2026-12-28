import Stagnation.All.Coercive

/-! Cost of the local correction. Localization of Fg gives the extra
power l^(3/2); the square of the correction costs 1/(bl). -/
open Set Filter Topology Tearing MeasureTheory
open Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.All
variable {D L S K T s b l : ℝ}

theorem pot_weight (s : ℝ) (v : L2) : ‖pot s v‖ ≤ 26000*‖weight v‖ := by
  apply L2.norm_le_of_ae (by norm_num)
  filter_upwards [pot_ae s v,mulL_ae wC1.bm v,ae_μp_pos] with x a e hx
  change weight v x = _ at e
  rw [a,e,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (w_pos _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (q_weight s hx).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [w_pos x,w_le x]) (by norm_num))

theorem size_weight (d : Control D) (hb : b ∈ Ioc (0:ℝ) 1)
    (S K s : ℝ) (x : Tear) :
    b * ‖weight (val Wave.Even x.1)‖^2 ≤ 6*D*size S K s b x := by
  have p := hb.1
  have k := size_total d hb S K s x
  have a : ‖H1.d x.1‖^2 ≤ total S K s x :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (le_add_of_nonneg_right (en_nonneg (sq_nonneg _) _))
  have v : b*‖trace x.1‖^2 ≤ ‖trace x.1‖^2/b := by
    rw [le_div_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ p.le hb.2 (n := 2))
      (sq_nonneg ‖trace x.1‖)]
  have l : ‖trace x.1‖^2/b ≤ size S K s b x :=
    (le_add_of_nonneg_left (bulk_nn _ _ _ _)).trans (le_add_of_nonneg_right (by positivity))
  have i := (v.trans l).trans (le_mul_of_one_le_left (size_nn _ _ _ p x) d.one)
  change b * ‖weight (H1.toL2 x.1)‖^2 ≤ _
  unfold trace at i
  linarith only [k,i,mul_le_mul_of_nonneg_left a p.le,
    mul_le_mul_of_nonneg_left (hardy x.1) p.le]

theorem fixed_cost (d : Control D) (hb : b ∈ Ioc (0:ℝ) 1) (hl : l ∈ Ioc (0:ℝ) b)
    (L S K s : ℝ) (x : Tear) :
    cost (fixed L b l) (c S K s) s x.1 0 ≤
    (3000000000*D*size S K s b x + L^2*penalty b l x.1) / (b*l) := by
  let v := val Wave.Even x.1
  have p := hb.1
  have q := hl.1
  have u := (size_nn S K s p x)
  have dp := d.pos
  have r := penalty_nn p q x.1
  have w := size_weight d hb S K s x
  have e := weighted_pair v (fun _ h => qdot_weight s h) (potD_ae s v)
  have m := pow_le_pow_left₀ (norm_nonneg _) (pot_weight s v) 2
  have f := norm_sub_le (pot s v) (((L/(b*l):ℝ):ℂ) • cut l v)
  have t := pow_le_pow_left₀ (norm_nonneg _) f 2
  have j := sq_nonneg (‖pot s v‖ - ‖((L/(b*l):ℝ):ℂ) • cut l v‖)
  have z : ‖((L/(b*l):ℝ):ℂ) • cut l v‖^2 = L^2*penalty b l x.1/(b*l) := by
    rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,penalty]
    change _ = L^2*(‖cut l v‖^2/(b*l))/(b*l)
    ring
  have h : cost (fixed L b l) (c S K s) s x.1 0 ≤
      400000000*‖weight v‖^2 + L^2*penalty b l x.1/(b*l) := by
    simp only [cost,form,map_zero,inner_zero_right,Complex.zero_re,mul_zero,add_zero,
      fixed,sub_apply,smul_apply,sub_zero]
    change ‖pot s v - ((L/(b*l):ℝ):ℂ) • cut l v‖^2/4 - (⟪v,potD s v⟫_ℂ).re/2 ≤ _
    linarith only [m,t,j,z,(abs_le.mp e).1,sq_nonneg ‖weight v‖,
      sq_nonneg ‖((L/(b*l):ℝ):ℂ) • cut l v‖]
  refine h.trans ?_
  rw [add_div]
  apply add_le_add_left
  rw [le_div_iff₀ (by positivity)]
  have i := mul_le_of_le_one_right (show 0 ≤ b*‖weight v‖^2 by positivity) (hl.2.trans hb.2)
  dsimp only [v] at i ⊢
  linarith only [w,i,mul_nonneg dp.le u]

def localRate (K b l : ℝ) := 1/(b*l) + K*l*√l/√b
theorem localRate_pos (hk : 0 < K) (hb : 0 < b) (hl : 0 < l) :
    0 < localRate K b l := by unfold localRate; positivity

theorem fixed_pair (L b l s : ℝ) (x : Tear) :
    (⟪(pot s - (fixed L b l).op s) (val Wave.Even x.1),
      val Wave.Even (flux Wave.Even H10 s x.2)⟫_ℂ).re =
    L/(b*l) * (⟪cut l (val Wave.Even x.1),cut l (field s (val H10 x.2))⟫_ℂ).re := by
  have e : val Wave.Even (flux Wave.Even H10 s x.2) = field s (val H10 x.2) := by
    change H1.toL2 (flux Wave.Even H10 s x.2 : H1) = _
    rw [flux_eq le_top,mulH_toL2,B_field]; rfl
  simp only [fixed,sub_sub_cancel,smul_apply,e,inner_smul_left,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← cut_sym l (cut l _),cut_cut]

theorem fixed_cross (hk : 0 < K) (hb : 0 < b) (hl : 0 < l) (hL : 0 ≤ L)
    (S s : ℝ) (x : Tear) :
    2*coupling K s*(⟪(pot s - (fixed L b l).op s) (val Wave.Even x.1),
      val Wave.Even (flux Wave.Even H10 s x.2)⟫_ℂ).re ≤
    L*β*(K*l*√l/√b)*(size S K s b x + penalty b l x.1) := by
  have bp := β_pos
  have a := norm_inner_le_norm (𝕜 := ℂ) (cut l (val Wave.Even x.1))
    (cut l (field s (val H10 x.2)))
  have m := (Complex.re_le_norm _).trans (a.trans
    (mul_le_mul_of_nonneg_left (cut_field hl s x.2) (norm_nonneg _)))
  have z : ‖dx H10 x.2‖^2 ≤ size S K s b x :=
    ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (bulk_g S K s x)).trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
  have h : ‖cut l (val Wave.Even x.1)‖^2 = b*l*penalty b l x.1 := penalty_eq hb hl x.1
  let A := ‖cut l (val Wave.Even x.1)‖
  have y : 2*A*‖dx H10 x.2‖ ≤ √b*√l*(size S K s b x + penalty b l x.1) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < √b*√l)
    have i := sq_nonneg (A - √b*√l*‖dx H10 x.2‖)
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt hl.le] at i
    rw [← mul_assoc (√b*√l) (√b*√l),← sq,mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt hl.le]
    dsimp only [A] at *
    linarith only [i,h,mul_le_mul_of_nonneg_left z (mul_pos hb hl).le]
  rw [fixed_pair,← mul_assoc]
  have rp := r_pos s
  have cp : 0 ≤ coupling K s := by unfold coupling; positivity
  refine (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*coupling K s*(L/(b*l)))).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coupling_le hk s) (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ L/(b*l) by positivity)) (by positivity)).trans ?_)
  calc
    _ = L*β*(K*l/b)*(2*A*‖dx H10 x.2‖) := by unfold A; field_simp
    _ ≤ L*β*(K*l/b)*(√b*√l*(size S K s b x + penalty b l x.1)) :=
      mul_le_mul_of_nonneg_left y (by positivity)
    _ = _ := by field_simp; rw [Real.sq_sqrt hb.le]

end Stagnation.All
