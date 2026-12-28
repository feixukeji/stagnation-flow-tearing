import Stagnation.Cauchy
import Stagnation.Tests
import Stagnation.Index

/-! Norm attainment is unnecessary. Time zero supplies the lower estimate
for bounded √S t. The two remaining short estimates are on individual
frequencies, with existential time and frequency in the lower bound. -/
open Set Filter Topology Tearing
noncomputable section
namespace Stagnation
variable {P S t k : ℝ}

theorem wave_nontrivial (hs : 0 < S) (hk : 0 < k) : Nontrivial (Wave.Initial S k) := by
  obtain ⟨x,hx,-⟩ := H1R.glue (H1.expE one_pos) (H1.expE one_pos) rfl
  have p : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    have h := H1.expE_f one_pos (le_refl 0)
    rw [← hx,H1.f_zero_apply] at h; norm_num at h
  have q := Wave.potentialPair (Wave.κ_pos hs hk 0)
  exact ⟨q (x,0),q (0,0),fun e => p (congrArg Prod.fst (q.injective e))⟩

theorem gain_zero (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) : gain P S k 0 = 1 := by
  haveI := wave_nontrivial hs hk
  unfold gain
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ one_pos.le
    intro v
    rw [Wave.time_zero hp hs hk,Wave.embed_norm,one_mul]
  obtain ⟨v,hv⟩ := exists_ne (0 : Wave.Initial S k)
  have h := (Wave.evolution P S k 0).le_opNorm v
  rw [Wave.time_zero hp hs hk,Wave.embed_norm] at h
  exact (one_le_of_le_mul_right₀ (norm_pos_iff.mpr hv) h)

theorem M_zero (hp : 0 ≤ P) (hs : 0 < S) : M P S 0 = 1 := by
  refine le_antisymm (M_le_of_gain hp hs le_rfl fun _ hk => ?_) ?_
  · rw [gain_zero hp hs hk,zero_div,Real.exp_zero,one_mul]
  simpa only [gain_zero hp hs one_pos,zero_div,Real.exp_zero,one_mul] using
    M_from_gain hp hs le_rfl one_pos

theorem peak_ge_one (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) : 1 ≤ peak P S t :=
  (M_zero hp hs).ge.trans (M_le_peak (wellPosed hp) hs ⟨le_rfl,ht⟩)

theorem safety_radius (hp : 0 ≤ P) (hs : 0 < S) {D : ℝ} (hd : 0 < D) (ht : 0 ≤ t) :
    IsGreatest {ε | 0 ≤ ε ∧ Safe P S ε D t} (D / peak P S t) := by
  have p := one_pos.trans_le (peak_ge_one hp hs ht)
  have r := div_pos hd p
  refine ⟨⟨r.le, (safe_iff (wellPosed hp) hs ht r hd).mpr ?_⟩,?_⟩
  · field_simp; exact le_rfl
  rintro ε ⟨he,h⟩
  rcases he.eq_or_lt with rfl|he
  · exact r.le
  rw [le_div_iff₀ p,mul_comm]
  exact (le_div_iff₀ he).mp ((safe_iff (wellPosed hp) hs ht he hd).mp h)

def ShortUpper (P : ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ S in atTop, ∀ t ∈ Icc 0 1, W S*t ≤ 1 →
    ∀ k > 0, gain P S k t ≤ C*shortScale S t

def ShortLower (P : ℝ) : Prop :=
  ∃ c > 0, ∃ L ≥ 1, ∀ᶠ S in atTop, ∀ t ∈ Icc 0 1, W S*t ≤ 1 → L ≤ Real.sqrt S*t →
    ∃ k > 0, ∃ u ∈ Icc 0 t, c*shortScale S t ≤ gain P S k u

theorem short_of_modes (hp : 0 ≤ P) (upper : ShortUpper P) (lower : ShortLower P) :
    ShortPeak P 1 := by
  obtain ⟨C,hC,a⟩ := upper
  obtain ⟨c,hc,L,hL,b⟩ := lower
  have l := one_pos.trans_le hL
  let d := (1+L)^(5/6:ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min c d⁻¹,lt_min hc (by positivity),Real.exp 1*C,by positivity,?_⟩
  filter_upwards [a,b,eventually_gt_atTop 0] with S ha hb hs
  intro t ht h
  have p : 0 ≤ shortScale S t := by have := ht.1; unfold shortScale; positivity
  constructor
  · rcases le_total L (Real.sqrt S*t) with q|q
    · obtain ⟨k,hk,u,hu,g⟩ := hb t ht h q
      have v := M_from_gain hp hs hu.1 hk
      have y : 1 ≤ Real.exp (u/2) := Real.one_le_exp (by linarith [hu.1])
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) p).trans
        (g.trans ((le_mul_of_one_le_left (norm_nonneg _) y).trans
          (v.trans (M_le_peak (wellPosed hp) hs hu))))
    have g : shortScale S t ≤ d := by
      have := ht.1
      unfold shortScale d; gcongr
    exact (mul_le_mul (min_le_right _ _) g p (by positivity)).trans
      ((inv_mul_cancel₀ hd.ne').le.trans (peak_ge_one hp hs ht.1))
  · refine csSup_le ⟨_,0,⟨le_rfl,ht.1⟩,rfl⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    apply M_le_of_gain hp hs hu.1
    intro k hk
    have h1 := ha u ⟨hu.1,hu.2.trans ht.2⟩
      ((mul_le_mul_of_nonneg_left hu.2 (Real.rpow_pos_of_pos hs (2/7:ℝ)).le).trans h) k hk
    have p' : Real.exp (u/2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hu.2,ht.2])
    have g : shortScale S u ≤ shortScale S t := by
      have := hu.1
      unfold shortScale; gcongr; exact hu.2
    rw [mul_assoc]
    exact mul_le_mul p' (h1.trans (mul_le_mul_of_nonneg_left g hC.le))
      (norm_nonneg _) (Real.exp_pos _).le

end Stagnation
