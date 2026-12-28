import Stagnation.All.Cost

/-! Uniform propagation of the two local energies. The hypothesis
`Supported` is used at each intermediate time with the same b and l. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.All
variable {C D L S K T s b l t P : ℝ}

def coeff (D L : ℝ) := 6000000000*D+2*L^2+4+L*β

theorem coeff_pos (d : Control D) (h : 1 ≤ L) : 0 < coeff D L := by
  have := d.pos; have := one_pos.trans_le h; have := β_pos; unfold coeff; positivity

theorem fixed_bill (d : Control D) (hk : 0 < K) (hL : 1 ≤ L)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : l ∈ Ioc (0:ℝ) b) (S s : ℝ) (x : Tear) :
    bill (fixed L b l) S K s x 0 ≤ coeff D L * localRate K b l *
      (size S K s b x + penalty b l x.1) := by
  have a := hb.1
  have g := hl.1
  have v := d.pos
  have p := one_pos.trans_le hL
  have q := β_pos
  have n := size_nn S K s a x
  have f := penalty_nn a g x.1
  let y := size S K s b x + penalty b l x.1
  have yn : 0 ≤ y := add_nonneg n f
  have r1 : 1/(b*l) ≤ localRate K b l := le_add_of_nonneg_right (by positivity)
  have r2 : K*l*√l/√b ≤ localRate K b l := le_add_of_nonneg_left (by positivity)
  have r3 : 1 ≤ localRate K b l := ((one_le_div (by positivity)).mpr
    (mul_le_one₀ hb.2 g.le (hl.2.trans hb.2))).trans r1
  have j : en (c S K s) x.2 ≤ localRate K b l*y := by
    refine le_trans ?_ (le_mul_of_one_le_left yn r3)
    exact (bulk_g S K s x).trans ((le_add_of_nonneg_right (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right f)))
  have h : cost (fixed L b l) (c S K s) s x.1 0 ≤
      (3000000000*D+L^2)*(localRate K b l*y) := by
    refine (fixed_cost d hb hl L S K s x).trans ?_
    rw [div_eq_mul_one_div]
    refine (mul_le_mul ?_ r1 (by positivity) (by positivity :
      0 ≤ (3000000000*D+L^2)*y)).trans_eq (by ring)
    unfold y
    linarith only [mul_nonneg v.le f,mul_nonneg (sq_nonneg L) n]
  have k := (fixed_cross hk a g p.le S s x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r2 (by positivity)) yn)
  rw [bill,coeff]
  unfold y at *
  linarith only [h,k,j]

theorem fixed_nn (valid : Valid T L C) (e : s ∈ Icc 0 (clock T))
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : l ∈ Ioc (0:ℝ) b) (j : Supported S K s b l)
    (x : Tear) : 0 ≤ energy (fixed L b l) S K s x :=
  nonneg_of_mul_nonneg_right ((add_nonneg (size_nn _ _ _ hb.1 x)
    (penalty_nn hb.1 hl.1 _)).trans (valid.2.2 _ _ _ _ _ e hb hl j x))
    (one_pos.trans_le valid.2.1)

theorem fixed_growth (valid : Valid T L C) (d : Control D) (hp : 0 ≤ P)
    (hs : 0 < S) (hk : 0 < K) (ht : t ∈ Icc 0 T)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : l ∈ Ioc (0:ℝ) b)
    (j : ∀ s ∈ Icc 0 (clock T), Supported S K s b l)
    {x : Tear} {y : ℝ → Tear} (dy : Differential Wave.Even H10 P S K x y) :
    energy (fixed L b l) S K (clock t) (y (clock t)) ≤
      energy (fixed L b l) S K 0 x *
        Real.exp (coeff D L * C * Real.exp (2*T) * t * localRate K b l) := by
  have p := localRate_pos hk hb.1 hl.1
  have q := coeff_pos d valid.1
  have m := one_pos.trans_le valid.2.1
  have a := clock_nonneg ht.1
  have v := clock_mono ht.2
  have z : (0:ℝ) ∈ Icc 0 (clock T) := ⟨le_rfl,a.trans v⟩
  refine le_trans (energy_bound _ le_top (Or.inr le_rfl) hp hs hk dy
    (by positivity : 0 ≤ coeff D L * localRate K b l * C) a ?_) ?_
  · intro s h u
    have i : s ∈ Icc 0 (clock T) := ⟨h.1,h.2.trans v⟩
    rw [mul_assoc _ C]
    exact (fixed_bill d hk valid.1 hb hl S s u).trans
      (mul_le_mul_of_nonneg_left (valid.2.2 _ _ _ _ _ i hb hl (j s i) u) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (fixed_nn valid z hb hl (j _ z) x)
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (clock_le ht)
    (show 0 ≤ coeff D L * localRate K b l * C by positivity)).trans_eq (by ring))

theorem fixed_input (hs : 0 < S) (hk : 0 < K) (hL : 1 ≤ L)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : 0 < l) (x : Tear) :
    b*sheet S K*energy (fixed L b l) S K 0 x ≤
      (sheet S K+156000+L)*total S K 0 x := by
  have p := sheet_pos hs hk
  have a := hb.1
  have h := one_pos.trans_le hL
  have v : en (c S K 0) x.1 ≤ total S K 0 x :=
    le_add_of_nonneg_right (en_nonneg (sq_nonneg _) _)
  have y := (weight_initial hs hk x.1).trans (mul_le_mul_of_nonneg_left v (by norm_num))
  have m := weighted_pair (val Wave.Even x.1) (fun _ h => q_weight 0 h) (pot_ae 0 _)
  have u : ‖cut l (H1.toL2 x.1)‖^2 ≤ l*(total S K 0 x/sheet S K) := by
    apply cut_uniform hl.le
    filter_upwards [H1.ae_eq x.1,ae_μp_pos] with r hr h _
    rw [hr,le_div_iff₀ p,mul_comm]
    have e := sup_sq x.1 p h.le
    rw [show c S K 0 = sheet S K ^ 2 by simp [c_sheet,Comoving.r,time]] at v
    exact e.trans v
  have t : b*sheet S K * penalty b l x.1 ≤ total S K 0 x := by
    unfold penalty
    field_simp at u ⊢
    linarith only [u]
  have g := mul_le_of_le_one_left (mul_nonneg p.le (total_nn S K 0 x)) hb.2
  have i := mul_le_of_le_one_left (mul_nonneg p.le (sq_nonneg ‖weight (val Wave.Even x.1)‖)) hb.2
  rw [fixed_eq,energy_eq]
  linarith only [g,i,y,mul_le_mul_of_nonneg_left (abs_le.mp m).1 (mul_pos a p).le,
    mul_le_mul_of_nonneg_left t h.le]

theorem fixed_output (valid : Valid T L C) (d : Control D)
    (e : s ∈ Icc 0 (clock T)) (hb : b ∈ Ioc (0:ℝ) 1)
    (hl : l ∈ Ioc (0:ℝ) b) (j : Supported S K s b l) (x : Tear) :
    b*total S K s x ≤ D*C*energy (fixed L b l) S K s x := by
  rw [mul_assoc D]
  exact (size_total d hb S K s x).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (penalty_nn hb.1 hl.1 x.1)).trans
      (valid.2.2 _ _ _ _ _ e hb hl j x)) d.pos.le)

end Stagnation.All
