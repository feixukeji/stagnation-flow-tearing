import Stagnation.Early2.Profile

/-! If the physical trajectory stays small, only the trace can survive
in the inner scaling. All constants are fixed before ε. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Early2
variable {P S K t k u s ε M : ℝ} {y : ℝ → Tear}

structure Quiet (k ε t : ℝ) (S K : ℝ) (y : ℝ → Tear) : Prop where
  eps : ε ∈ Ioc (0:ℝ) 1
  small : k ≤ ε^2
  low : ∀ u ∈ Icc 0 t, k^4 * total S K (clock u) (y (clock u)) ≤ ε^4

structure Flat (k s M ε : ℝ) (x : Tear) : Prop where
  bound : 1 ≤ M
  eps : ε ∈ Ioc (0:ℝ) 1
  small : k ≤ ε
  tr : ‖trace x.1‖ ≤ M
  amp : k^2 * ‖amplitude s x.1‖ ≤ ε
  der : k * ‖H1.d (rest s x.1)‖ ≤ ε
  vel : k * ‖dx H10 x.2‖ ≤ ε
  amass : k^2 * ‖val Wave.Even x.1‖ ≤ ε
  gmass : k^2 * ‖val H10 x.2‖ ≤ ε

theorem time_inverse {u : ℝ} (hu : 0 ≤ u) : clock (time u) = u := by
  rw [clock,time,max_eq_left hu,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.exp_log (by positivity)]
  ring

theorem material_interval {u : ℝ} (hu : u ∈ Icc 0 (clock t)) :
    time u ∈ Icc 0 t := by
  rw [time,max_eq_left hu.1]
  constructor
  · exact div_nonneg (Real.log_nonneg (by linarith [hu.1])) (by norm_num)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),Real.log_le_iff_le_exp (by linarith [hu.1]),
    mul_comm t,← clock_factor]
  linarith [hu.2]

theorem trace_control (h : Scale S K t k)
    (v : k^2 * size S K s (k^2) (y s) ≤ M) :
    ‖trace (y s).1‖^2 ≤ M := by
  have p := h.ksq.1
  have l : ‖trace (y s).1‖^2/k^2 ≤ size S K s (k^2) (y s) :=
    (le_add_of_nonneg_left (bulk_nn _ _ _ _)).trans (le_add_of_nonneg_right (by positivity))
  have e := (mul_le_mul_of_nonneg_left l p.le).trans v
  rwa [mul_div_cancel₀ _ p.ne'] at e

theorem crude_bill {x : Tear} (tr : ‖trace x.1‖^2 ≤ M) (S K s : ℝ) :
    bill potential S K s x 0 ≤ 2000000000*(M + total S K s x) := by
  let a := val Wave.Even x.1
  have p := pow_le_pow_left₀ (norm_nonneg _) (pot_weight s a) 2
  have q := weighted_pair a (fun _ h => qdot_weight s h) (potD_ae s a)
  have g : ‖weight a‖^2 ≤ 2*‖trace x.1‖^2 + 4*‖dx Wave.Even x.1‖^2 := hardy x.1
  have w : ‖dx Wave.Even x.1‖^2 ≤ en (c S K s) x.1 :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [bill_zero,total]
  dsimp only [a] at p q g
  linarith only [p,(abs_le.mp q).1,g,w,tr,sq_nonneg ‖trace x.1‖,
    sq_nonneg ‖dx Wave.Even x.1‖,en_nonneg (show 0 ≤ c S K s from sq_nonneg _) x.2]

def ceiling (M : ℝ) :=
  1 + Grow.potSize + Real.exp 2 * 2000000000 * (M+1)

theorem trial_energy (hp : 0 ≤ P) (h : Scale S K t k) (hm : 1 ≤ M)
    (d : Differential Wave.Even H10 P S K (data k) y) (q : Quiet k ε t S K y)
    (tr : ∀ u ∈ Icc 0 t, ‖trace (y (clock u)).1‖^2 ≤ M) (hu : u ∈ Icc 0 t) :
    energy potential S K (clock u) (y (clock u)) ≤ ceiling M := by
  have p := h.k0
  have ep := q.eps.1
  have cp := one_pos.trans_le hm
  obtain ⟨v,cv,dv,e⟩ := extend_solution d
  let B := 2000000000*(M+1/k^4)
  have bp : 0 < B := by unfold B; positivity
  have a := clock_nonneg hu.1
  have r := energy_integral potential le_top (Or.inr le_rfl) hp h.S0 h.K0 dv cv
    (continuous_const (y := (0:Wave.Even))) (continuous_const (y := B)) a (by
      intro s hs
      have i := material_interval (show s ∈ Icc 0 (clock t) from ⟨hs.1,hs.2.trans (clock_mono hu.2)⟩)
      have b := tr _ i
      have g := (q.low _ i).trans (pow_le_one₀ ep.le q.eps.2)
      rw [time_inverse hs.1] at b g
      rw [e _ hs.1]
      refine (crude_bill b S K s).trans ?_
      have l : total S K s (y s) ≤ 1/k^4 := by
        rw [le_div_iff₀ (by positivity),mul_comm]; exact g
      unfold B; linarith only [l])
  rw [e _ a,dv.1,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at r
  have l : clock u ≤ Real.exp 2*k^4 :=
    (clock_le (h.upper hu)).trans (by rw [mul_one]; gcongr; exact hu.2.trans h.visc)
  have i : k^4*B ≤ 2000000000*(M+1) := by
    unfold B
    have m := mul_le_of_le_one_left cp.le (pow_le_one₀ p.le h.k1 (n := 4))
    field_simp
    linarith only [m]
  unfold ceiling
  linarith only [h.data_energy,r,mul_le_mul_of_nonneg_right l bp.le,
    mul_le_mul_of_nonneg_left i (Real.exp_pos 2).le]

theorem flat_bulk (h : Scale S K t k) (hu : u ∈ Icc 0 t) (q : Quiet k ε t S K y)
    (hm : 1 ≤ M) (tr : ‖trace (y (clock u)).1‖^2 ≤ M)
    (en : energy potential S K (clock u) (y (clock u)) ≤ ceiling M)
    {A : ℝ} (ha : 1 ≤ A)
    (amp : ∀ s (a : H1), s ∈ Icc 0 (clock 1) →
      ‖amplitude s a‖^2 ≤ A*(‖H1.d a‖^2+‖trace a‖^2)) :
    let x := y (clock u)
    let D := √(A*(1+M))
    k^2*‖amplitude (clock u) x.1‖ ≤ D*ε^2 ∧
    k^2*bulk S K (clock u) x ≤ (ceiling M+2*M*D)*ε^2 := by
  intro x D
  have p := h.k0
  have ep := q.eps.1
  have ap := one_pos.trans_le ha
  have mp := one_pos.trans_le hm
  have a : k^4 ≤ ε^4 := by
    linarith only [pow_le_pow_left₀ p.le q.small 2,
      pow_le_pow_of_le_one p.le h.k1 (by decide : 2 ≤ 4)]
  have b : ‖H1.d x.1‖^2 ≤ total S K (clock u) x :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (le_add_of_nonneg_right (en_nonneg (sq_nonneg _) _))
  have ab : k^2*‖amplitude (clock u) x.1‖ ≤ D*ε^2 := by
    apply le_of_sq_le_sq _ (by unfold D; positivity)
    rw [mul_pow,mul_pow,show D^2 = A*(1+M) from Real.sq_sqrt (by positivity)]
    have v := (mul_le_mul_of_nonneg_left b (pow_nonneg p.le 4)).trans (q.low _ hu)
    have i := mul_le_mul a tr (sq_nonneg _) (pow_nonneg ep.le 4)
    linarith only [mul_le_mul_of_nonneg_left (amp _ x.1 (h.clock_mem hu)) (pow_nonneg p.le 4),
      mul_le_mul_of_nonneg_left (add_le_add v i) ap.le]
  refine ⟨ab,?_⟩
  have j := Complex.re_le_norm (conj (trace x.1)*amplitude (clock u) x.1)
  rw [norm_mul,RCLike.norm_conj] at j
  have l : ‖trace x.1‖ ≤ M := le_of_sq_le_sq (tr.trans (by nlinarith)) mp.le
  have w := (mul_le_mul_of_nonneg_left j (r_pos _).le).trans
    (mul_le_of_le_one_left (by positivity) (r_le (clock u)))
  have f := mul_le_mul l ab (by positivity) mp.le
  have g : 0 ≤ ceiling M := by have := Grow.potSize_nn; unfold ceiling; positivity
  rw [All.diagonal] at en
  dsimp only [x] at *
  linarith only [mul_le_mul_of_nonneg_left en (sq_nonneg k),f,
    mul_le_mul_of_nonneg_left w (sq_nonneg k),mul_le_mul_of_nonneg_right
      ((show k^2 ≤ k by nlinarith [h.k1]).trans q.small) g]

theorem flat_of_bulk {B R : ℝ} (h : Scale S K t k) (hu : u ∈ Icc 0 t)
    (q : Quiet k ε t S K y) (hm : 1 ≤ M) (tr : ‖trace (y (clock u)).1‖^2 ≤ M)
    (hb : 0 < B) (b : k^2*bulk S K (clock u) (y (clock u)) ≤ B*ε^2)
    (hr : 1 ≤ R) (dr : ∀ s (a : H1), ‖H1.d (rest s a)‖^2 ≤ R*(remSq s a + ‖trace a‖^2)) :
    let x := y (clock u)
    let D := √(R*(B+M)) + Real.exp 1^2 * √B + √B
    k*‖H1.d (rest (clock u) x.1)‖ ≤ D*ε ∧ k*‖dx H10 x.2‖ ≤ D*ε ∧
    k^2*‖val Wave.Even x.1‖ ≤ D*ε ∧ k^2*‖val H10 x.2‖ ≤ D*ε := by
  intro x D
  have p := h.k0
  have e := q.eps.1
  have m := one_pos.trans_le hm
  have r := one_pos.trans_le hr
  have c0 := (c_pos h.S0 h.K0 (clock u)).le
  have v : k^2 ≤ ε^2 := (show k^2 ≤ k by nlinarith [h.k1]).trans q.small
  have g := (mul_le_mul_of_nonneg_left (bulk_g S K (clock u) x) h.ksq.1.le).trans b
  have n : c S K (clock u)*‖val Wave.Even x.1‖^2 ≤ bulk S K (clock u) x :=
    (le_add_of_nonneg_left (remSq_nn _ _)).trans (le_add_of_nonneg_right (en_nonneg c0 _))
  have mass (z : ℝ) (i : c S K (clock u)*z^2 ≤ bulk S K (clock u) x) :
      k^2*z ≤ D*ε := by
    have f := c_floor h.S0 h.K0 (h.clock_mem hu)
    rw [h.sheet_eq] at f
    refine le_trans (b := Real.exp 1^2 * √B * ε) ?_
      (mul_le_mul_of_nonneg_right (by unfold D; linarith [Real.sqrt_nonneg B, Real.sqrt_nonneg (R*(B+M))]) e.le)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.exp 1^2 * √B),mul_pow (Real.exp 1^2),Real.sq_sqrt hb.le]
    have l := (mul_le_mul_of_nonneg_left i h.ksq.1.le).trans b
    linarith only [mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ k^2*z^2),
      mul_le_mul_of_nonneg_left l (show 0 ≤ Real.exp 1^4 by positivity)]
  refine ⟨?_,?_,mass _ n,mass _ ((le_add_of_nonneg_left (sq_nonneg _)).trans (bulk_g _ _ _ _))⟩
  · refine le_trans (b := √(R*(B+M))*ε) ?_
      (mul_le_mul_of_nonneg_right (by
        unfold D
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)) e.le)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ R*(B+M))]
    have l := (mul_le_mul_of_nonneg_left (bulk_ge S K (clock u) x) h.ksq.1.le).trans b
    have t := mul_le_mul v tr (sq_nonneg _) (sq_nonneg _)
    dsimp only [x] at *
    linarith only [mul_le_mul_of_nonneg_left (add_le_add l t) r.le,
      mul_le_mul_of_nonneg_left (dr (clock u) (y (clock u)).1) (sq_nonneg k)]
  · refine le_trans (b := √B*ε) ?_
      (mul_le_mul_of_nonneg_right (by unfold D; exact le_add_of_nonneg_left (by positivity)) e.le)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hb.le]
    exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg c0 (sq_nonneg _))) h.ksq.1.le).trans g

theorem flat_trial (hp : 0 ≤ P) :
    ∃ M ≥ 1, ∃ D ≥ 1, ∀ {S K t k ε : ℝ}, Scale S K t k → D*ε ≤ 1 →
      ∀ {y : ℝ → Tear}, Differential Wave.Even H10 P S K (data k) y →
      Quiet k ε t S K y → ∀ u ∈ Icc 0 t, Flat k (clock u) M (D*ε) (y (clock u)) := by
  obtain ⟨M,hm,w⟩ := trial_size hp
  obtain ⟨A,ha,a⟩ := amplitude_bound
  obtain ⟨R,hr,v⟩ := rest_bound
  let F := √(A*(1+M))
  let B := ceiling M+2*M*F
  let G := √(R*(B+M)) + Real.exp 1^2*√B + √B
  let D := 1+F+G
  have m := one_pos.trans_le hm
  have f : 0 ≤ F := Real.sqrt_nonneg _
  have g : 0 ≤ G := by unfold G; positivity
  have bp : 0 < B := by
    have := Grow.potSize_nn
    unfold B ceiling; positivity
  have d : 1 ≤ D := by unfold D; linarith
  refine ⟨M,hm,D,d,?_⟩
  intro S K t k ε h de y dy q u hu
  have tr := fun z hz => trace_control (y := y) h (w h dy z hz)
  have l := trial_energy hp h hm dy q tr hu
  obtain ⟨i,j⟩ := flat_bulk h hu q hm (tr u hu) l ha a
  obtain ⟨i1,i2,i3,i4⟩ := flat_of_bulk h hu q hm (tr u hu) bp j hr v
  have ep := q.eps.1
  have ez : ε^2 ≤ ε := by nlinarith [q.eps.2]
  have b := mul_le_mul_of_nonneg_right (show G ≤ D by unfold D; linarith) ep.le
  exact ⟨hm,⟨mul_pos (one_pos.trans_le d) ep,de⟩,q.small.trans (ez.trans
    (le_mul_of_one_le_left ep.le d)),le_of_sq_le_sq ((tr u hu).trans (by nlinarith)) m.le,
    i.trans (mul_le_mul (show F ≤ D by unfold D; linarith) ez (sq_nonneg _)
      (one_pos.trans_le d).le),i1.trans b,i2.trans b,i3.trans b,i4.trans b⟩

end Stagnation.Early2
