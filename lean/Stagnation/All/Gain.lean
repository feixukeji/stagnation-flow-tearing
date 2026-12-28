import Stagnation.All.TwoWeights

/-! Conversion to the physical norm. The constants are fixed before
the averaging length is chosen. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
noncomputable section
namespace Stagnation.All
variable {A B C D L P S K T b l t : ℝ}

def major (C K k b l t : ℝ) :=
  C / (b*√k) * Real.exp (C*t*localRate K b l)

theorem major_nn (hc : 0 ≤ C) (hb : 0 < b) (K k l t : ℝ) : 0 ≤ major C K k b l t :=
  by unfold major; positivity

theorem major_mono (hc : 0 ≤ C) (e : C ≤ D) (hk : 0 < K) (hb : 0 < b)
    (hl : 0 < l) (ht : 0 ≤ t) (k : ℝ) :
    major C K k b l t ≤ major D K k b l t := by
  have := localRate_pos hk hb hl
  have := hc.trans e
  unfold major; gcongr

theorem tear_conversion (valid : Valid T L C) (d : Control D) (hp : 0 ≤ P)
    (hs : 0 < S) (hk : 0 < K) (ha : sheet S K ≤ A) (ht : t ∈ Icc 0 T)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : l ∈ Ioc (0:ℝ) b)
    (j : ∀ s ∈ Icc 0 (clock T), Supported S K s b l)
    {x : Tear} {y : ℝ → Tear} (dy : Differential Wave.Even H10 P S K x y) :
    (b*√(sheet S K))^2 * physicalSq S K t (y (clock t)) ≤
      (Real.exp T*D*C*(A+156000+L)) *
      Real.exp (coeff D L * C * Real.exp (2*T) * t * localRate K b l) * physicalSq S K 0 x := by
  have a := sheet_pos hs hk
  have bp := hb.1
  have dp := d.pos
  have cp := one_pos.trans_le valid.2.1
  have e : clock t ∈ Icc 0 (clock T) := ⟨clock_nonneg ht.1,clock_mono ht.2⟩
  have i := (fixed_input hs hk valid.1 hb hl.1 x).trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (add_le_add_left ha _) _) (total_nn _ _ _ _))
  have o := fixed_output valid d e hb hl (j _ e) (y (clock t))
  have g := fixed_growth valid d hp hs hk ht hb hl j dy
  rw [physical_zero,physicalSq,mul_pow,Real.sq_sqrt a.le]
  have z := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2)
    (show 0 ≤ b^2 * sheet S K * total S K (clock t) (y (clock t)) from
      mul_nonneg (by positivity) (total_nn _ _ _ _))
  have h := mul_le_mul_of_nonneg_left (o.trans (mul_le_mul_of_nonneg_left g (by positivity)))
    (show 0 ≤ Real.exp T * b * sheet S K by positivity)
  have u := mul_le_mul_of_nonneg_right i (show 0 ≤ Real.exp T * D * C *
    Real.exp (coeff D L * C * Real.exp (2*T) * t * localRate K b l) by positivity)
  linarith only [z,h,u]

theorem tearing_major (hp : 0 ≤ P) (T : ℝ) (hA : 0 < A) :
    ∃ F > 0, ∀ S > 0, ∀ K > 0, sheet S K ≤ A →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ l ∈ Ioc (0:ℝ) b,
    (∀ s ∈ Icc 0 (clock T), Supported S K s b l) →
    ∀ t ∈ Icc 0 T, BlockBound Wave.Even H10 P S K t (major F K (sheet S K) b l t) := by
  obtain ⟨L,C,v⟩ := coercive T
  obtain ⟨D,d⟩ := controls
  let a := Real.exp T*D*C*(A+156000+L)
  let e := coeff D L*C*Real.exp (2*T)
  have h := coeff_pos d v.1
  have cp := one_pos.trans_le v.2.1
  have dp := d.pos
  have lp := one_pos.trans_le v.1
  have ap : 0 < a := by unfold a; positivity
  have ep : 0 < e := by unfold e; positivity
  let F := max (√a) e
  have fp : 0 < F := ep.trans_le (le_max_right _ _)
  refine ⟨F,fp,?_⟩
  intro S hs K hk ha b hb l hl j t ht x y dy
  have k := sheet_pos hs hk
  have bp := hb.1
  have i := tear_conversion v d hp hs hk ha ht hb hl j dy
  have af : a ≤ F^2 := by
    have p : √a ≤ F := le_max_left _ _
    simpa [Real.sq_sqrt ap.le] using pow_le_pow_left₀ (Real.sqrt_nonneg _) p 2
  have ef : e ≤ 2*F := by linarith [show e ≤ F from le_max_right _ _]
  have q := localRate_pos hk hb.1 hl.1
  have r : Real.exp (e*t*localRate K b l) ≤ Real.exp (F*t*localRate K b l)^2 := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ef (mul_nonneg ht.1 q.le)]
  have z := i.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul af r (Real.exp_pos _).le (sq_nonneg _)) (physical_nn _ _ _ _))
  rw [major,mul_pow,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rwa [mul_comm]

theorem two_rate (K : ℝ) (hb : 0 < b) :
    localRate K b b = K*b + 1/b^2 := by
  rw [localRate,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hb).ne',sq,add_comm]

theorem two_odd (hp : 0 ≤ P) (T : ℝ) (hA : 0 < A) :
    ∃ D > 0, ∀ S ≥ 1, ∀ K > 0, sheet S K ≤ A → ∀ b ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 T,
    BlockBound H10 Wave.Even P S K t (major D K (sheet S K) b b t) := by
  obtain ⟨C,hc,a⟩ := oddSmall hp T
  let D := C*(1+√A)+1
  have p : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have dp := one_pos.trans_le p
  refine ⟨D,dp,?_⟩
  intro S hs K hk k b hb t ht
  have h := one_pos.trans_le hs
  have i := sheet_pos h hk
  have u := ht.1
  have v := hb.1
  have w : 0 ≤ tau S t := mul_nonneg (Real.sqrt_nonneg _) u
  apply (a S hs K hk t ht).mono (by positivity)
  have j : b*√(sheet S K) ≤ √A :=
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hb.2).trans (Real.sqrt_le_sqrt k)
  have z : K*b*t ≤ D*t*localRate K b b := by
    rw [two_rate K v,mul_comm D,mul_assoc t]
    rw [mul_comm _ t]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) p)) u
  have m : 1+K*b*t ≤ Real.exp (D*t*localRate K b b) := by
    linarith [Real.add_one_le_exp (D*t*localRate K b b)]
  rw [major,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m dp.le)
  rw [mul_assoc C,show (1+tau S t*√(sheet S K))*(b*√(sheet S K)) = b*√(sheet S K)+K*b*t by
    rw [show K*b*t = b*(K*t) by ring,← sheet_tau h K t]
    linear_combination b*tau S t * Real.sq_sqrt i.le]
  unfold D
  linarith [mul_le_mul_of_nonneg_left j hc.le,show 0 ≤ C * √A * (K*b*t) by positivity,
    show 0 ≤ K*b*t by positivity]

theorem two (hp : 0 ≤ P) (T : ℝ) : Two P T := by
  intro R hr
  obtain ⟨C,hc,u⟩ := tearing_major hp T (Real.sqrt_pos.mpr hr)
  obtain ⟨D,hd,v⟩ := two_odd hp T (Real.sqrt_pos.mpr hr)
  refine ⟨max C D,lt_max_of_lt_left hc,?_⟩
  intro S hs K hk b hb j t ht
  have h := one_pos.trans_le hs
  have i : sheet S K ≤ √R := Real.le_sqrt_of_sq_le
    (j.trans (mul_le_of_le_one_right hr.le hb.2))
  rw [← two_rate K hb.1]
  exact gain_of_blocks hp h hk ht.1 (major_nn (by positivity) hb.1 _ _ _ _)
    ((u _ h _ hk i _ hb b ⟨hb.1,le_rfl⟩ (fun _ _ => Or.inl rfl) t ht).mono
      (major_nn hc.le hb.1 _ _ _ _)
      (major_mono hc.le (le_max_left _ _) hk hb.1 hb.1 ht.1 _))
    ((v _ hs _ hk i _ hb t ht).mono (major_nn hd.le hb.1 _ _ _ _)
      (major_mono hd.le (le_max_right _ _) hk hb.1 hb.1 ht.1 _))

end Stagnation.All
