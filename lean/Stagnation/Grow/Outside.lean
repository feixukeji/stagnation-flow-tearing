import Stagnation.Grow.Tails
import Stagnation.All.High

open Set Filter Topology Stagnation.All
noncomputable section
namespace Stagnation.Grow
variable {P T S K t c : ℝ}

private def major (S t c D : ℝ) :=
  D * (prefactor S * (1+W S*t)) * Real.exp (c/4*(W S*t))

private theorem low (hc : 0 < c) (two : Two P T) (small : Small P T) :
    ∃ a ∈ Ioc (0:ℝ) 1, ∃ D > 0, ∀ᶠ S in atTop, ∀ K > 0, normalized S K ≤ a →
    ∀ t ∈ Icc 0 T, gain P S K t ≤ major S t c D := by
  obtain ⟨C,hC,est⟩ := two 1 one_pos
  obtain ⟨A,hA,sm⟩ := small 1 one_pos
  let L := max 1 (8*C/c)
  have hL : 1 ≤ L := le_max_left _ _
  have lp := one_pos.trans_le hL
  let a := min 1 (c/8/(C*L))
  have ha : a ≤ 1 := min_le_left _ _
  have ap : 0 < a := lt_min one_pos (by positivity)
  have f : C * (1/L^2) ≤ c/8 := by
    have z : 8*C/c ≤ L := le_max_right _ _
    rw [div_le_iff₀ hc] at z
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) hc.le]
  let D := max A (C * Real.exp C)
  have td : Tendsto (fun S => L*rho S^2) atTop (𝓝 0) := by
    simpa [rho,neg_div] using ((tendsto_rpow_neg_atTop
      (show (0:ℝ) < 1/14 by norm_num)).pow 2).const_mul L
  refine ⟨a,⟨ap,ha⟩,D,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop 1,pref_top.eventually (eventually_ge_atTop 1),
    td.eventually (gt_mem_nhds one_pos)] with S hS hp hl
  intro K hk hq t ht
  have hs := one_pos.trans_le hS
  have hw := W_pos hs
  have tp := ht.1
  have q := norm_positive hs hk
  have ep := Real.one_le_exp (show 0 ≤ c/4*(W S*t) by positivity)
  rw [major]
  rcases le_or_gt (K*t) 1 with h|h
  · refine (sm S hS K hk t ht h).trans ?_
    have z := low_pref hs hk tp (hq.trans ha)
    refine le_trans (mul_le_mul (show A ≤ D from le_max_left _ _)
      (show 1 + tau S t * √(sheet S K) ≤ prefactor S * (1+W S*t) by linarith)
      (by unfold tau; positivity) (hA.le.trans (le_max_left _ _))) ?_
    exact le_mul_of_one_le_right (by have : 0 < D := hA.trans_le (le_max_left _ _); positivity) ep
  obtain ⟨b,hb,hb',pb,eb⟩ := choose_length hs hk h hL hl.le (hq.trans ha)
  have x : C*(normalized S K*L + 1/L^2) ≤ c/4 := by
    have v := (le_div_iff₀ (mul_pos hC lp)).mp (hq.trans (min_le_right _ _))
    linarith
  have e : C*t*(K*b + 1/b^2) ≤ C+c/4*(W S*t) := by
    linarith [mul_le_mul_of_nonneg_left eb hC.le,
      mul_le_mul_of_nonneg_right x (mul_nonneg hw.le tp)]
  refine (est S hS K hk b hb hb' t ht).trans ?_
  rw [← mul_one_div C]
  have bp := hb.1
  have pf := pref_pos hs
  calc
    _ ≤ C*(prefactor S * (1+W S*t))*Real.exp (C+c/4*(W S*t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pb.trans
        (by linarith)) hC.le) (Real.exp_le_exp.mpr e) (Real.exp_pos _).le (by positivity)
    _ = C*Real.exp C*(prefactor S * (1+W S*t))*Real.exp (c/4*(W S*t)) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

private theorem upper (hc : 0 < c) (high : High P T) (large : Large P T) :
    ∃ b ≥ 1, ∃ D > 0, ∀ᶠ S in atTop, ∀ K > 0, b ≤ normalized S K →
    ∀ t ∈ Icc 0 T, gain P S K t ≤ major S t c D := by
  obtain ⟨C,hC,est⟩ := high 1 one_pos
  obtain ⟨A,hA,big⟩ := large
  have lim : Tendsto (fun x : ℝ => C*x^(-6/5:ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_rpow_neg_atTop
      (show (0:ℝ) < 6/5 by norm_num)).const_mul C
  obtain ⟨b,hb⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds
    (by positivity : 0 < c/4)))
  let D := max A C
  have hd : 0 < D := hA.trans_le (le_max_left _ _)
  refine ⟨max 1 b,le_max_left _ _,D,hd,?_⟩
  filter_upwards [est,eventually_ge_atTop 1,pref_top.eventually (eventually_ge_atTop 1)]
    with S h hS hp
  intro K hk hq t ht
  have hs := one_pos.trans_le hS
  have hw := W_pos hs
  have tp := ht.1
  have hx := mul_nonneg hw.le tp
  have pf : 1 ≤ prefactor S * (1+W S*t) := one_le_mul_of_one_le_of_one_le hp (by linarith)
  rw [major]
  rcases le_total (cutoff T) (sheet S K) with z|z
  · refine (big S hS K hk z t ht).trans ((show A ≤ D from le_max_left _ _).trans ?_)
    exact (le_mul_of_one_le_right hd.le pf).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have q := (max_le_iff.mp hq).1
  have v := hb _ (max_le_iff.mp hq).2
  have p : sheet S K ^ (-5/2:ℝ) ≤ prefactor S := by
    rw [← rho_pref hs]
    apply Real.rpow_le_rpow_of_nonpos (rho_pos hs) _ (by norm_num)
    rw [sheet_eq hs]
    exact le_mul_of_one_le_left (rho_pos hs).le q
  refine (h K hk q z t ht).trans (mul_le_mul (mul_le_mul
    (show C ≤ D from le_max_right _ _) (p.trans
      (le_mul_of_one_le_right (pref_pos hs).le (le_add_of_nonneg_right hx)))
    (by unfold sheet; positivity) hd.le) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (by positivity))
  linarith [mul_le_mul_of_nonneg_right v.le hx]

theorem outsideBand (hP : 0 ≤ P) (hT : 0 ≤ T) (large : Large P T)
    (high : High P T) (two : Two P T) (small : Small P T) : OutsideBand P T := by
  obtain ⟨c,hc,bc⟩ := B_lower hP hT
  obtain ⟨a,ha,A,hA,lo⟩ := low hc two small
  obtain ⟨b,hb,B',hB,hi⟩ := upper hc high large
  let D := max 1 (max A B')
  have d : 1 ≤ D := le_max_left _ _
  have hd := one_pos.trans_le d
  have l : 1 ≤ D * (1+4/c) :=
    one_le_mul_of_one_le_of_one_le d (le_add_of_nonneg_right (by positivity))
  refine ⟨a,ha.1,b,ha.2.trans hb,_,Real.log_nonneg l,1/2,by norm_num,?_⟩
  filter_upwards [lo,hi,eventually_gt_atTop 0] with S u v hs
  intro K hk hq t ht _
  apply tail_le hc hs ht.1 (bc t ht) hd
  have hp := pref_pos hs
  have hw := W_pos hs
  have h := ht.1
  rcases not_and_or.mp hq with q|q
  · refine (u K hk (le_of_not_ge q) t ht).trans ?_
    unfold major
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  refine (v K hk (le_of_not_ge q) t ht).trans ?_
  unfold major
  gcongr
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem outside (hp : 0 ≤ P) (ht : 0 < T) : OutsideBand P T :=
  outsideBand hp ht.le (All.large hp T) (All.high hp T) (All.two hp T) (All.small hp T)

end Stagnation.Grow
