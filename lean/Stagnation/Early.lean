import Stagnation.Late

/-! Short-time inversion and the transition at S^(5/28). -/
open Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Stagnation

def early (S r : ℝ) := r^(6/5:ℝ) / Real.sqrt S

theorem transition {S : ℝ} (hs : 0 < S) : early S (prefactor S) = (W S)⁻¹ := by
  rw [early,prefactor,W,Real.sqrt_eq_rpow,← Real.rpow_mul hs.le,← Real.rpow_sub hs,
    ← Real.rpow_neg hs.le]
  norm_num

theorem early_mul {a r : ℝ} (S : ℝ) (ha : 0 < a) (hr : 0 < r) :
    early S (a*r) = a^(6/5:ℝ) * early S r := by
  unfold early; rw [Real.mul_rpow ha.le hr.le,mul_div_assoc]

theorem early_bounds {S r : ℝ} (hS : 0 < S) (hW : 1 ≤ W S)
    (h : 1 ≤ r) (hb : r ≤ prefactor S) :
    0 < early S r ∧ early S r ≤ 1 ∧ W S * early S r ≤ 1 ∧
    r ≤ shortScale S (early S r) ∧ shortScale S (early S r) ≤ 2*r := by
  have hr := one_pos.trans_le h
  have hw := W_pos hS
  have hs := Real.sqrt_pos.mpr hS
  have e : early S r ≤ (W S)⁻¹ := by
    rw [← transition hS]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hr.le hb (by norm_num)) hs.le
  refine ⟨div_pos (by positivity) hs, e.trans (inv_le_one_of_one_le₀ hW),
    (mul_le_mul_of_nonneg_left e hw.le).trans (mul_inv_cancel₀ hw.ne').le,?_⟩
  have a := Real.one_le_rpow h (show (0:ℝ) ≤ 6/5 by norm_num)
  have b : (r^(6/5:ℝ))^(5/6:ℝ) = r := by rw [← Real.rpow_mul hr.le]; norm_num
  rw [shortScale,early, mul_div_cancel₀ _ hs.ne']
  constructor
  · exact b.ge.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  calc
    _ ≤ (2*r^(6/5:ℝ))^(5/6:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = (2:ℝ)^(5/6:ℝ) * r := by rw [Real.mul_rpow (by norm_num) (by positivity),b]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (5/6:ℝ) ≤ 1)).trans (Real.rpow_one _).le) hr.le

variable {P : ℝ} {ε D : ℝ → ℝ}
local notation "R" => (fun S => D S / ε S)
local notation "τ" => (fun S => first P S (ε S) (D S))

theorem early_probe (sh : ShortPeak P 1) :
    ∃ a > 0, ∃ b > 0, ∀ᶠ S in atTop, ∀ r : ℝ, 1 ≤ r → r ≤ prefactor S →
      0 < early S r ∧ a*r ≤ peak P S (early S r) ∧ peak P S (early S r) ≤ b*r := by
  obtain ⟨c,hc,C,hC,h⟩ := sh
  refine ⟨c,hc,C*2,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,W_top.eventually (eventually_ge_atTop 1)]
    with S he hS hw
  intro r hr hb
  obtain ⟨a,b,d,f,g⟩ := early_bounds hS hw hr hb
  obtain ⟨l,u⟩ := he _ ⟨a.le,b⟩ d
  exact ⟨a,(mul_le_mul_of_nonneg_left f hc.le).trans l,
    u.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left g hC.le)⟩

theorem time_short (wp : WellPosed P) (sh : ShortPeak P 1)
    (hp : ∀ᶠ S in atTop, 0 < ε S ∧ ε S < D S) (hr : Tendsto R atTop atTop)
    (hs : Tendsto (fun S => R S / prefactor S) atTop (𝓝 0)) :
    Comparable τ (fun S => early S (R S)) := by
  obtain ⟨a,ha,b,hb,h⟩ := early_probe sh
  have ev : ∀ c > 0, ∀ᶠ S in atTop, 1 ≤ c*R S ∧ c*R S ≤ prefactor S := by
    intro c hc
    filter_upwards [hr.eventually (eventually_ge_atTop (1/c)),
      hs.eventually (gt_mem_nhds (one_div_pos.mpr hc)),eventually_gt_atTop 0] with S hr' hs' hS
    have e := (div_le_iff₀ hc).mp hr'
    have e' := (div_lt_div_iff₀ (pref_pos hS) hc).mp hs'
    constructor <;> linarith
  let x := 1/(2*b)
  let y := 2/a
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  refine ⟨x^(6/5:ℝ),by positivity,y^(6/5:ℝ),by positivity,?_⟩
  filter_upwards [hp,ev x hx,ev y hy,h,eventually_gt_atTop 0] with S hd ex ey e hS
  have hR : 0 < R S := div_pos (hd.1.trans hd.2) hd.1
  obtain ⟨-, -, u⟩ := e _ ex.1 ex.2
  obtain ⟨t, l,-⟩ := e _ ey.1 ey.2
  rw [← early_mul S hx hR, ← early_mul S hy hR]
  have i : b * (x * R S) < R S := by unfold x; have hd0 := hd.1; have hD := hd.1.trans hd.2; field_simp; all_goals linarith
  have j : R S < a * (y * R S) := by unfold y; have hd0 := hd.1; have hD := hd.1.trans hd.2; field_simp; all_goals linarith
  exact ⟨lower_time wp hS hd.1 (u.trans_lt i),
    upper_time wp hS t hd.1 (hd.1.trans hd.2) (j.trans_le l)⟩

theorem late_probe (hP : 0 ≤ P) (wp : WellPosed P) (sh : ShortPeak P 1) (la : LatePeak P 1)
    {K : ℝ} (hK : 0 < K) :
    ∃ b > 0, ∀ᶠ S in atTop, K * prefactor S < peak P S (b * (W S)⁻¹) := by
  obtain ⟨C,hC,e,-,he,h⟩ := la
  obtain ⟨d,hd,lo⟩ := B_lower hP one_pos.le
  obtain ⟨b,hb⟩ := exists_gt (max 1 ((Real.log K + C) / (d/2)))
  have h1 := (le_max_left _ _).trans_lt hb
  have h2 := (div_lt_iff₀ (half_pos hd)).mp ((le_max_right _ _).trans_lt hb)
  have h0 := one_pos.trans h1
  refine ⟨b,h0,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,he.eventually (gt_mem_nhds (half_pos hd)),
    W_top.eventually (eventually_ge_atTop b)] with S hS h' he' hw
  have hw0 := W_pos hS
  let t := b * (W S)⁻¹
  have t0 : 0 < t := by unfold t; positivity
  have te : W S * t = b := by unfold t; field_simp
  have t1 : t ≤ 1 := by unfold t; rw [← div_eq_mul_inv,div_le_one hw0]; exact hw
  have a := (abs_le.mp (h' t ⟨t0.le,t1⟩ (h1.le.trans te.ge))).1
  have c := mul_le_mul_of_nonneg_left (lo t ⟨t0.le,t1⟩) hw0.le
  rw [← mul_assoc,te] at c
  rw [te] at a
  apply (Real.log_lt_log_iff (mul_pos hK (pref_pos hS)) (peak_pos wp sh hS t0.le)).mp
  rw [Real.log_mul hK.ne' (pref_pos hS).ne',log_pref hS]
  change _ < Real.log (peak P S t)
  linarith [mul_lt_mul_of_pos_right he' h0]

theorem time_transition (hP : 0 ≤ P) (wp : WellPosed P)
    (sh : ShortPeak P 1) (la : LatePeak P 1)
    (hp : ∀ᶠ S in atTop, 0 < ε S ∧ ε S < D S)
    (hs : ∃ c > 0, ∃ C > 0, ∀ᶠ S in atTop, c*prefactor S ≤ R S ∧ R S ≤ C*prefactor S) :
    Comparable τ (fun S => (W S)⁻¹) := by
  obtain ⟨c,hc,C,hC,h⟩ := hs
  obtain ⟨a,ha,b,hb,g⟩ := early_probe sh
  obtain ⟨y,hy,j⟩ := late_probe hP wp sh la hC
  let x := min 1 (c/(2*b))
  have hx : 0 < x := lt_min one_pos (by positivity)
  have e : b*x < c := by
    have f := (le_div_iff₀ (by positivity : 0 < 2*b)).mp (min_le_right 1 (c/(2*b)))
    unfold x; linarith
  refine ⟨x^(6/5:ℝ),by positivity,y,hy,?_⟩
  filter_upwards [hp,h,g,j,eventually_gt_atTop 0,pref_top.eventually (eventually_ge_atTop (1/x))]
    with S hd h' g' j' hS hp'
  have p := pref_pos hS
  have i : 1 ≤ x * prefactor S := by rw [mul_comm]; exact (div_le_iff₀ hx).mp hp'
  have k : x * prefactor S ≤ prefactor S := mul_le_of_le_one_left p.le (min_le_left _ _)
  have u := (g' _ i k).2.2
  rw [early_mul S hx p, transition hS, ← mul_assoc] at u
  exact ⟨lower_time wp hS hd.1 (u.trans_lt ((mul_lt_mul_of_pos_right e p).trans_le h'.1)),
    upper_time wp hS (mul_pos hy (inv_pos.mpr (W_pos hS))) hd.1
      (hd.1.trans hd.2) (h'.2.trans_lt j')⟩

end Stagnation
