import Stagnation.All.OddEnergy
import Stagnation.All.Small

/-! Uniform control of the velocity and the flux mass on the odd block. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.All
variable {P S K T s t : ℝ}

theorem q_weight (s : ℝ) {x : ℝ} (hx : 0 < x) : |q s x| ≤ 26000 * w x ^ 2 := by
  have p := r_pos s
  have v : x^2*|q s x| ≤ 12800 := by
    rw [q,abs_mul,abs_of_nonneg (sq_nonneg _)]
    linarith only [V_decay (mul_pos p hx)]
  rw [w,abs_of_pos hx,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [v,q_bound s hx,mul_nonneg (sq_nonneg (x-1)) (abs_nonneg (q s x))]

theorem qdot_weight (s : ℝ) {x : ℝ} (hx : 0 < x) : |qdot s x| ≤ 3500000 * w x ^ 2 := by
  have p := mul_pos (r_pos s) hx
  have u : r s^4 ≤ r s^2 := pow_le_pow_of_le_one (r_pos s).le (r_le s) (by decide)
  have v : x^2*|qdot s x| ≤ 1700000 := by
    rw [qdot,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ r s ^ 4)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul u (abs_add_le _ _)
      (abs_nonneg _) (sq_nonneg _)) (sq_nonneg x)).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [V_decay p,z_decay p]
  rw [w,abs_of_pos hx,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [v,qdot_bound s hx,mul_nonneg (sq_nonneg (x-1)) (abs_nonneg (qdot s x))]

theorem weighted_pair {A : Mult} {f : ℝ → ℝ} (v : L2) {C : ℝ}
    (b : ∀ x > 0, |f x| ≤ C * w x ^ 2)
    (a : ∀ᵐ x ∂μp, A v x = (f x:ℂ)*v x) :
    |(⟪v,A v⟫_ℂ).re| ≤ C * ‖weight v‖^2 := by
  have i := integrates_mul v (f := fun x => v x) (Eventually.of_forall fun _ => rfl) A f a
  rw [← i.2,← Real.norm_eq_abs,L2.norm_sq,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae i.1.norm ((L2.memLp (weight v)).norm.integrable_sq.const_mul C) ?_)
  filter_upwards [ae_μp_pos,mulL_ae wC1.bm v] with x hx e
  change weight v x = _ at e
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _),e,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b x hx) (sq_nonneg _)

theorem energy_initial (S K : ℝ) (x : Other) :
    energy potential S K 0 x ≤ 104001 * total S K 0 x := by
  have l := weighted_pair (val H10 x.1) (fun _ h => q_weight 0 h) (pot_ae 0 _)
  have a := pow_le_pow_left₀ (norm_nonneg _) (hardy_zero x.1) 2
  have e : ‖dx H10 x.1‖^2 ≤ total S K 0 x :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (le_add_of_nonneg_right (en_nonneg (sq_nonneg _) _))
  rw [energy_eq]
  linarith only [e,a,(abs_le.mp l).1]

def oddCap (T : ℝ) := 104001 * Real.exp (22*clock T)
theorem oddCap_pos (T : ℝ) : 0 < oddCap T := by unfold oddCap; positivity

theorem odd_control (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K)
    {x : Other} {y : ℝ → Other} (d : Differential H10 Wave.Even P S K x y)
    (e : s ∈ Icc 0 (clock T)) :
    c S K s * ‖val H10 (y s).1‖^2 + en (c S K s) (y s).2 ≤ energy potential S K s (y s) ∧
    energy potential S K s (y s) ≤ oddCap T * total S K 0 x := by
  constructor
  · rw [energy_eq,total]
    change _ ≤ (‖dx H10 (y s).1‖^2 + c S K s * ‖val H10 (y s).1‖^2) +
      en (c S K s) (y s).2 - _
    linarith only [odd_free s (y s).1]
  refine (odd_energy hp hs hk d e.1).trans ?_
  unfold oddCap
  rw [mul_right_comm 104001]
  exact mul_le_mul (energy_initial S K x) (Real.exp_le_exp.mpr (by linarith [e.2]))
    (Real.exp_pos _).le (mul_nonneg (by norm_num) (total_nn _ _ _ _))

theorem c_floor (hs : 0 < S) (hk : 0 < K) (e : s ∈ Icc 0 (clock T)) :
    sheet S K ^ 2 ≤ Real.exp T ^ 4 * c S K s := by
  have h := pow_le_pow_left₀ zero_le_one (r_floor e) 4
  rw [c_sheet]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (sheet S K))]

theorem odd_mass (hs : 0 < S) (hk : 0 < K) (e : s ∈ Icc 0 (clock T)) (x : Other) :
    sheet S K ^ 2 * total S K s x ≤
      (sheet S K ^ 2 + 11*Real.exp T ^ 4)*energy potential S K s x := by
  let a := val H10 x.1
  have b := (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) a (pot s a)).trans
    (mul_le_mul_of_nonneg_left (pot_bound s a) (norm_nonneg _)))
  have l : (⟪a,pot s a⟫_ℂ).re ≤ 11*‖a‖^2 := by
    linarith only [b,mul_le_mul_of_nonneg_right
      (pow_le_one₀ (r_pos s).le (r_le s) (n := 2)) (sq_nonneg ‖a‖)]
  have v : c S K s * ‖a‖^2 ≤ energy potential S K s x := by
    rw [energy_eq,total,en]
    dsimp only [a]
    linarith only [odd_free s x.1,en_nonneg (c_pos hs hk s).le x.2]
  have u := mul_le_mul_of_nonneg_left v (show 0 ≤ Real.exp T ^ 4 by positivity)
  have j := mul_le_mul_of_nonneg_right (c_floor hs hk e) (sq_nonneg ‖a‖)
  have p := mul_le_mul_of_nonneg_left l (sq_nonneg (sheet S K))
  dsimp only [a] at u j p
  rw [energy_eq] at u ⊢
  linarith only [u,j,p]

def OddInverse (P T : ℝ) : Prop :=
  ∃ C > 0, ∀ S ≥ 1, ∀ K > 0, sheet S K ≤ cutoff T → ∀ t ∈ Icc 0 T,
    BlockBound H10 Wave.Even P S K t (C / sheet S K)

theorem odd_inverse (hp : 0 ≤ P) (T : ℝ) : OddInverse P T := by
  let A := cutoff T^2 + 11*Real.exp T^4
  have ap : 0 < A := by unfold A; positivity
  have bp := oddCap_pos T
  refine ⟨√(Real.exp T*A*oddCap T),by positivity,?_⟩
  intro S hS K hk k t ht x y d
  have hs := one_pos.trans_le hS
  have p := sheet_pos hs hk
  have e : clock t ∈ Icc 0 (clock T) := ⟨clock_nonneg ht.1,clock_mono ht.2⟩
  have l := (odd_mass hs hk e (y (clock t))).trans
    (mul_le_mul_of_nonneg_left (odd_control hp hs hk d e).2 (by positivity))
  rw [physical_zero,physicalSq,div_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have a : sheet S K^2 + 11*Real.exp T^4 ≤ A :=
    add_le_add_left (pow_le_pow_left₀ p.le k 2) _
  calc
    _ = Real.exp t*(sheet S K^2 * total S K (clock t) (y (clock t))) := by ring
    _ ≤ Real.exp T*(A*(oddCap T * total S K 0 x)) := by
      have n := total_nn S K 0 x
      exact mul_le_mul (Real.exp_le_exp.mpr ht.2)
        (l.trans (mul_le_mul_of_nonneg_right a (by positivity)))
        (mul_nonneg (sq_nonneg _) (total_nn _ _ _ _)) (Real.exp_pos _).le
    _ = _ := by ring

end Stagnation.All
