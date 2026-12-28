import Stagnation.All.Gain
import Stagnation.Early2.Upper

/-! Optimize the averaging length in the upper tail. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
noncomputable section
namespace Stagnation.All
variable {P S K T q R d k b l t : ℝ}

theorem high_powers (hs : 0 < S) (K : ℝ) :
    W S * sheet S K ^ 4 = normalized S K ^ 4 ∧
    K * sheet S K ^ 2 = W S * normalized S K ^ 3 := by
  have e : K = normalized S K * freqScale S :=
    (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs (3/7:ℝ)).ne').symm
  rw [sheet_q hs]
  constructor
  · rw [mul_pow,mul_left_comm,← Real.rpow_mul_natCast hs.le,W,← Real.rpow_add hs]
    norm_num
  conv_lhs => lhs; rw [e]
  have f : freqScale S * (S^(-(1/14):ℝ))^2 = W S := by
    rw [freqScale,← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs,W]; norm_num
  rw [mul_pow,← f]
  ring

def ratio (d q : ℝ) := d^(14/5:ℝ) / q^(14/5:ℝ)
def highCoeff (R d : ℝ) := R^2/d^(14/5:ℝ) + d^(21/5:ℝ)/R

theorem ratio_size (hd : 0 < d) (h : d ≤ q) : ratio d q ∈ Ioc (0:ℝ) 1 := by
  have qp := hd.trans_le h
  exact ⟨by unfold ratio; positivity,(div_le_one (by positivity)).mpr
    (Real.rpow_le_rpow hd.le h (by norm_num))⟩

theorem ratio_first (hd : 0 < d) (hq : 0 < q) :
    1 / (q^4 * ratio d q) = 1/d^(14/5:ℝ) * q^(-6/5:ℝ) := by
  have e : q^4 * q^(-6/5:ℝ) = q^(14/5:ℝ) := by
    rw [← Real.rpow_natCast q 4,← Real.rpow_add hq]; norm_num
  rw [ratio]
  field_simp
  linarith only [e]

theorem ratio_second (hd : 0 < d) (hq : 0 < q) :
    q^3 * ratio d q * √(ratio d q) = d^(21/5:ℝ) * q^(-6/5:ℝ) := by
  have e (x : ℝ) (h : 0 < x) : x^(14/5:ℝ) * √(x^(14/5:ℝ)) = x^(21/5:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul h.le,← Real.rpow_add h]; norm_num
  have v : q^(-6/5:ℝ)*q^(21/5:ℝ) = q^3 := by
    rw [← Real.rpow_add hq]; norm_num
  rw [ratio,Real.sqrt_div (by positivity),mul_assoc,div_mul_div_comm,e _ hd,e _ hq,← v]
  field_simp

theorem high_rate (hR : 0 < R) (hs : 0 < S) (hk : 0 < K) (hd : 0 < d)
    (hb : b = sheet S K ^ 2 / R) (hl : l = b * ratio d (normalized S K)) :
    localRate K b l = highCoeff R d * W S * normalized S K ^ (-6/5:ℝ) := by
  have p := sheet_pos hs hk
  have a := norm_positive hs hk
  have w := W_pos hs
  have b0 : 0 < b := by rw [hb]; positivity
  have j : 0 < ratio d (normalized S K) := by unfold ratio; positivity
  obtain ⟨e,g⟩ := high_powers hs K
  have x : 1/(b*l) = R^2/d^(14/5:ℝ) * W S * normalized S K ^ (-6/5:ℝ) := by
    calc
      _ = R^2*W S*(1/(normalized S K^4 * ratio d (normalized S K))) := by
        rw [hl,hb,← e]; field_simp
      _ = _ := by rw [ratio_first hd a]; ring
  have y : K*l*√l/√b = d^(21/5:ℝ)/R * W S * normalized S K^(-6/5:ℝ) := by
    rw [hl,Real.sqrt_mul b0.le]
    calc
      _ = (K*sheet S K^2/R) * ratio d (normalized S K) * √(ratio d (normalized S K)) := by
        have sq := Real.sqrt_pos.mpr b0
        field_simp
        rw [hb]; field_simp
      _ = W S/R * (normalized S K^3 * ratio d (normalized S K) * √(ratio d (normalized S K))) :=
        by rw [g]; ring
      _ = _ := by rw [ratio_second hd a]; ring
  rw [localRate,x,y,highCoeff]
  ring

def highMaj (D S K t : ℝ) := D * sheet S K ^ (-5/2:ℝ) *
  Real.exp (D*(W S*t)*normalized S K ^ (-6/5:ℝ))

theorem high_major {F D : ℝ} (hR : 0 < R) (hs : 0 < S) (hk : 0 < K) (hd : 0 < d)
    (hf : 0 < F) (d1 : F*R ≤ D) (d2 : F*highCoeff R d ≤ D)
    (hb : b = sheet S K ^ 2 / R) (hl : l = b * ratio d (normalized S K))
    (ht : 0 ≤ t) :
    major F K (sheet S K) b l t ≤ highMaj D S K t := by
  have p := sheet_pos hs hk
  have a := norm_positive hs hk
  have w := W_pos hs
  have v : F/(b*√(sheet S K)) = F*R*sheet S K^(-5/2:ℝ) := by
    have e : sheet S K^2 * √(sheet S K) = sheet S K ^ (5/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast (sheet S K) 2,← Real.rpow_add p]; norm_num
    rw [hb,div_mul_eq_mul_div,e,neg_div,Real.rpow_neg p.le]
    field_simp
  rw [major,v,high_rate hR hs hk hd hb hl,highMaj]
  have m := mul_le_mul_of_nonneg_right d2
    (show 0 ≤ W S*t*normalized S K ^ (-6/5:ℝ) by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right d1 (by positivity))
    (Real.exp_le_exp.mpr (by linarith only [m]))
    (Real.exp_pos _).le (mul_nonneg ((mul_pos hf hR).le.trans d1) (by positivity))

theorem high_odd {B D : ℝ} (hs : 0 < S) (hk : 0 < K) (ht : 0 ≤ t)
    (hb : 0 < B) (h : sheet S K ≤ cutoff T) (e : B*cutoff T ^ (3/2:ℝ) ≤ D) :
    B / sheet S K ≤ highMaj D S K t := by
  have p := sheet_pos hs hk
  have a := norm_positive hs hk
  have w := W_pos hs
  have z : 0 < cutoff T := p.trans_le h
  have dp := (show 0 < B*cutoff T ^ (3/2:ℝ) by positivity).trans_le e
  have i := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow p.le h
    (by norm_num : (0:ℝ) ≤ 3/2)) hb.le).trans e
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (by positivity)) : D*sheet S K^(-5/2:ℝ) ≤ highMaj D S K t)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right i (by positivity :
    0 ≤ sheet S K ^ (-5/2:ℝ)))
  rw [mul_assoc,← Real.rpow_add p,show (3/2:ℝ)+ -5/2 = -1 by norm_num,
    Real.rpow_neg p.le,Real.rpow_one,div_eq_mul_inv]

theorem high (hp : 0 ≤ P) (T : ℝ) : High P T := by
  intro d hd
  have c0 : 0 < cutoff T := by unfold cutoff; positivity
  obtain ⟨F,hf,f⟩ := tearing_major hp T c0
  obtain ⟨B,hb,g⟩ := odd_inverse hp T
  let R := cutoff T^2 + Real.exp T^4
  have hR : 0 < R := by unfold R; positivity
  let D := max (max (F*R) (F*highCoeff R d)) (B*cutoff T^(3/2:ℝ))
  have d1 : F*R ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have d2 : F*highCoeff R d ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have dp := (mul_pos hf hR).trans_le d1
  refine ⟨D,dp,?_⟩
  filter_upwards [eventually_ge_atTop 1] with S hS
  intro K hk q h t ht
  have hs := one_pos.trans_le hS
  have p := sheet_pos hs hk
  let b := sheet S K ^ 2/R
  have bp : b ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold b; positivity,(div_le_one hR).mpr ((pow_le_pow_left₀ p.le h 2).trans
      (le_add_of_nonneg_right (by positivity)))⟩
  let l := b * ratio d (normalized S K)
  have a := ratio_size hd q
  have lp : l ∈ Ioc (0:ℝ) b := ⟨mul_pos bp.1 a.1,mul_le_of_le_one_right bp.1.le a.2⟩
  have v : ∀ s ∈ Icc 0 (clock T), Supported S K s b l := by
    intro s e
    right
    unfold b
    rw [div_le_iff₀ hR,mul_comm]
    exact (c_floor hs hk e).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (sq_nonneg _)) (c_pos hs hk s).le)
  have i := high_major hR hs hk hd hf d1 d2 (show b = _ from rfl) (show l = _ from rfl) ht.1
  have j := high_odd hs hk ht.1 hb h (show B*cutoff T^(3/2:ℝ) ≤ D from le_max_right _ _)
  exact gain_of_blocks hp hs hk ht.1 (by positivity)
    ((f S hs K hk h b bp l lp v t ht).mono (major_nn hf.le bp.1 _ _ _ _) i)
    ((g S hS K hk h t ht).mono (by positivity) j)

theorem bounds (hp : 0 ≤ P) (T : ℝ) : Bounds P T :=
  ⟨large hp T,odd hp T,high hp T,two hp T,small hp T⟩

theorem shortUpper (hp : 0 ≤ P) : ShortUpper P :=
  shortUpper_of_bounds (large hp 1) (high hp 1) (two hp 1) (small hp 1)

end Stagnation.All
