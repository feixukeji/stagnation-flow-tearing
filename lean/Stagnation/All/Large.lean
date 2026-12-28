import Stagnation.All.Integral
import Stagnation.All.Scales

/-! The high-frequency cutoff works for the entire trajectory, including
the inviscid velocity equation. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.All
variable {P S K T t s C : ℝ}
variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]

def BlockBound (X Y : Submodule ℂ H1) [CompleteSpace X] [CompleteSpace Y]
    (P S K t C : ℝ) : Prop :=
  ∀ (x : X × Y) (y : ℝ → X × Y), Differential X Y P S K x y →
    physicalSq S K t (y (clock t)) ≤ C^2 * physicalSq S K 0 x

theorem gain_of_blocks (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (a : BlockBound Wave.Even H10 P S K t C) (b : BlockBound H10 Wave.Even P S K t C) :
    gain P S K t ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  obtain ⟨w,e,o,h⟩ := Wave.block_of_solves hs hk ((Wave.wellposed hp hs hk v).1)
  dsimp only at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [h t ht,Wave.rec_energy hs hk ht,mul_pow,Wave.initial_norm hs hk]
  rw [mul_left_comm (C^2),mul_add (C^2)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (a _ (fun s => (w s).1) e) (b _ (fun s => (w s).2) o)) (by norm_num)

theorem total_nn (S K s : ℝ) (x : X × Y) : 0 ≤ total S K s x :=
  add_nonneg (en_nonneg (sq_nonneg _) _) (en_nonneg (sq_nonneg _) _)

theorem physical_nn (S K t : ℝ) (x : X × Y) : 0 ≤ physicalSq S K t x :=
  mul_nonneg (Real.exp_pos _).le (total_nn _ _ _ _)

theorem BlockBound.mono {D : ℝ} (h : BlockBound X Y P S K t C) (hc : 0 ≤ C) (e : C ≤ D) :
    BlockBound X Y P S K t D := fun x w d =>
  (h x w d).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc e 2) (physical_nn _ _ _ _))

theorem clock_mono : Monotone clock := by
  intro a b h
  unfold clock
  gcongr

theorem c_sheet (S K s : ℝ) : c S K s = (sheet S K * r s^2)^2 := by
  rw [c,δ,sheet,div_eq_mul_inv,mul_comm K]

theorem r_floor (h : s ∈ Icc 0 (clock T)) : 1 ≤ Real.exp T * r s := by
  have a : time s ≤ T := by
    rw [time,max_eq_left h.1,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
      Real.log_le_iff_le_exp (by linarith [h.1]),mul_comm T,← clock_factor]
    linarith [h.2]
  rw [r,← Real.exp_add]
  exact Real.one_le_exp (by linarith)

theorem c_large (h : cutoff T ≤ sheet S K) (a : s ∈ Icc 0 (clock T)) :
    25 * r s^2 ≤ c S K s := by
  have p : 5 ≤ sheet S K * r s := by
    unfold cutoff at h
    linarith [r_floor a,mul_le_mul_of_nonneg_right h (r_pos s).le]
  rw [c_sheet]
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) p 2
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (r s))]

theorem energy_eq (S K s : ℝ) (x : X × Y) :
    energy potential S K s x = total S K s x -
      (⟪val X x.1,pot s (val X x.1)⟫_ℂ).re := by
  unfold energy corrected total quad potential
  dsimp; ring

theorem large_equiv (h : 25 * r s^2 ≤ c S K s) (x : X × Y) :
    total S K s x ≤ 2 * energy potential S K s x ∧
    energy potential S K s x ≤ 2 * total S K s x := by
  let a := val X x.1
  have m : |(⟪a,pot s a⟫_ℂ).re| ≤ r s^2 * 11 * ‖a‖^2 := by
    refine (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (pot_bound s a) (norm_nonneg _)).trans_eq (by ring)))
  have l : 25*r s^2 * ‖a‖^2 ≤ total S K s x :=
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
      ((le_add_of_nonneg_left (sq_nonneg ‖dx X x.1‖)).trans
        (le_add_of_nonneg_right (en_nonneg (sq_nonneg _) _)))
  rw [energy_eq]
  unfold a at *
  constructor <;> linarith only [(abs_le.mp m).1,(abs_le.mp m).2,l,total_nn S K s x]

theorem bill_zero (S K s : ℝ) (x : X × Y) :
    bill potential S K s x 0 = 2*(‖pot s (val X x.1)‖^2/4 -
      (⟪val X x.1,potD s (val X x.1)⟫_ℂ).re/2 + 2*en (c S K s) x.2) := by
  simp [bill,cost,potential,form]

theorem large_bill (h : 25 * r s^2 ≤ c S K s) (x : X × Y) :
    bill potential S K s x 0 ≤ 2000 * energy potential S K s x := by
  let a := val X x.1
  have m := pow_le_pow_left₀ (norm_nonneg _) (pot_bound s a) 2
  have n := (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm (𝕜 := ℂ) a (potD s a)).trans
      (mul_le_mul_of_nonneg_left (potD_bound s a) (norm_nonneg _)))
  have j : r s^4 ≤ r s^2 :=
    pow_le_pow_of_le_one (r_pos s).le (r_le s) (by decide)
  have l : 25*r s^4 * ‖a‖^2 ≤ en (c S K s) x.1 :=
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left j
      (by norm_num : (0:ℝ) ≤ 25)).trans h) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  rw [bill_zero]
  have e := (large_equiv h x).1
  unfold total at e
  unfold a at *
  linarith only [m,(abs_le.mp n).1,l,e,en_nonneg (show 0 ≤ c S K s from sq_nonneg _) x.2,
    en_nonneg (show 0 ≤ c S K s from sq_nonneg _) x.1]

theorem physical_zero (S K : ℝ) (x : X × Y) :
    physicalSq S K 0 x = total S K 0 x := by simp [physicalSq,clock]

theorem large_block (hX : H10 ≤ X) (h : Opposite X Y)
    (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K)
    (hz : cutoff T ≤ sheet S K) (ht : t ∈ Icc 0 T) :
    BlockBound X Y P S K t (√(4 * Real.exp T * Real.exp (2000*clock T))) := by
  intro x w d
  have mt := clock_mono ht.2
  have st := clock_nonneg ht.1
  have b := energy_bound potential hX h hp hs hk d (by norm_num : (0:ℝ) ≤ 2000) st
    (fun s p y => large_bill (c_large hz ⟨p.1,p.2.trans mt⟩) y)
  have e := (large_equiv (c_large hz ⟨st,mt⟩) (w (clock t))).1
  have f := (large_equiv (c_large hz ⟨le_rfl,st.trans mt⟩) x).2
  rw [physical_zero,physicalSq,Real.sq_sqrt (by positivity)]
  have n := total_nn S K 0 x
  calc
    _ ≤ Real.exp t * (2 * (2 * total S K 0 x * Real.exp (2000*clock t))) :=
      mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left
        (b.trans (mul_le_mul_of_nonneg_right f (Real.exp_pos _).le)) (by norm_num)))
          (Real.exp_pos _).le
    _ ≤ Real.exp T * (2 * (2 * total S K 0 x * Real.exp (2000*clock T))) := by
      gcongr; exact ht.2
    _ = _ := by ring

theorem large (hp : 0 ≤ P) (T : ℝ) : Large P T := by
  refine ⟨√(4 * Real.exp T * Real.exp (2000*clock T)),by positivity,?_⟩
  intro S hs K hk hz t ht
  have h := one_pos.trans_le hs
  exact gain_of_blocks hp h hk ht.1 (by positivity)
    (large_block le_top (Or.inr le_rfl) hp h hk hz ht)
    (large_block le_rfl (Or.inl le_rfl) hp h hk hz ht)

end Stagnation.All
