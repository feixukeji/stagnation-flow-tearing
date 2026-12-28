import Stagnation.Local
/-! Uniform control on compact intervals by the square root of Q₀
after removal of the G direction. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation

structure Mean where
  ω : ℝ → ℝ
  cont : Continuous ω
  norm : (∫ x in (1:ℝ)..2, ω x * G x) = 1

namespace Mean
variable (w : Mean)

def A (u : H1) : ℂ := ∫ x in (1:ℝ)..2, (w.ω x : ℂ) * H1.f u x

theorem bound : ∃ C ≥ 1, ∀ x ∈ Icc (1:ℝ) 2, |w.ω x| ≤ C := by
  obtain ⟨K,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (w.cont.continuousOn (s := Icc 1 2))
  refine ⟨max 1 K,le_max_left _ _,fun x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (h x hx).trans (le_max_right _ _)

theorem profile_A : w.A profile = 1 := by
  have e : (w.A profile) = ((∫ x in (1:ℝ)..2, w.ω x * G x : ℝ) : ℂ) := by
    rw [A, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    dsimp only
    rw [profile_f (one_pos.le.trans hx.1),Complex.ofReal_mul]
  rw [e,w.norm]; norm_num

theorem map_sub (u v : H1) : w.A (u-v) = w.A u - w.A v := by
  have c := Complex.continuous_ofReal.comp w.cont
  unfold A
  simp_rw [H1.f_sub,mul_sub]
  exact intervalIntegral.integral_sub (c.mul (H1.f_continuous u) |>.intervalIntegrable _ _)
    (c.mul (H1.f_continuous v) |>.intervalIntegrable _ _)

theorem map_smul (a : ℂ) (u : H1) : w.A (a • u) = a*w.A u := by
  unfold A
  simp_rw [H1.f_smul,mul_left_comm _ a]
  exact intervalIntegral.integral_const_mul _ _

theorem local_bound {C B : ℝ} (hC : ∀ x ∈ Icc (1:ℝ) 2, |w.ω x| ≤ C)
    (u : H1) (hu : ∀ x ∈ Icc (1:ℝ) 2, ‖H1.f u x‖ ≤ B) : ‖w.A u‖ ≤ C*B := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 (by norm_num))
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := 2)
    (f := fun x => (w.ω x : ℂ) * H1.f u x) (C := C*B) fun x hx => by
      rw [uIoc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
      have h := Ioc_subset_Icc_self hx
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hC _ h) (hu _ h) (norm_nonneg _) h0
  norm_num at e
  exact e

theorem mass_bound {C : ℝ} (hC : ∀ x ∈ Icc (1:ℝ) 2, |w.ω x| ≤ C)
    (u : H1) : ‖w.A u‖ ≤ C*‖H1.toL2 u‖ := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 (by norm_num))
  have hf : MemLp (fun x => (‖H1.f u x‖:ℂ)) 2 μp := by
    refine MemLp.of_le (H1.f_memLp u)
      (Complex.continuous_ofReal.comp (H1.f_continuous u).norm).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by simp
  have h := norm_integral_le_sqrt (a := 1) (b := 2) hf (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_ofReal,Complex.norm_real,Real.norm_eq_abs] at h
  have z : ∫ x in (1:ℝ)..2, ‖H1.f u x‖ ≤ ‖H1.toL2 u‖ := by
    simp only [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _), ← H1.norm_toL2_sq,
      Real.sqrt_sq (norm_nonneg _)] at h
    norm_num at h
    exact (le_abs_self _).trans h
  apply le_trans _ (mul_le_mul_of_nonneg_left z h0)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (Eventually.of_forall fun x hx => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC x (Ioc_subset_Icc_self hx)) (norm_nonneg _))
    (((H1.f_continuous u).norm.intervalIntegrable _ _).const_mul _)

theorem exists_mean : Nonempty Mean := by
  let D := ∫ x in (1:ℝ)..2, G x
  have d : 0 < D := by
    obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
      (show (Icc (1:ℝ) 2).Nonempty from ⟨1,by norm_num⟩) G_cont.continuousOn
    have a := intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 2)
      (intervalIntegrable_const (c := G x)) (G_cont.intervalIntegrable 1 2 (μ := volume))
      (fun _ h => hm h)
    refine lt_of_lt_of_le ?_ a
    simpa using G_pos (one_pos.trans_le hx.1)
  refine ⟨fun _ => 1/D,continuous_const,?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact one_div_mul_cancel d.ne'
end Mean

theorem compact_quotient {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K ≥ 0, ∀ (v : H10) (x y : ℝ), x ∈ Icc a b → y ∈ Icc a b →
    ‖H1.f v y / G y - H1.f v x / G x‖ ≤ K * √(Qr 0 v) := by
  let F := fun t => (G t ^ 2)⁻¹
  have c : ContinuousOn F (Icc a b) := fun t ht =>
    ((G_cont.continuousAt.pow 2).inv₀ (pow_ne_zero 2 (G_pos (ha.trans_le ht.1)).ne')).continuousWithinAt
  have i : IntegrableOn F (Ioc a b) := c.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let K := √(∫ t in Ioc a b, F t)
  have hn : 0 ≤ ∫ t in Ioc a b, F t := integral_nonneg fun t => by unfold F; positivity
  have r : ∀ (v : H10) (x y : ℝ), x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      ‖H1.f v y / G y - H1.f v x / G x‖ ≤ K * √(Qr 0 v) := by
    intro v x y hx hy h
    apply quot_diff v (ha.trans_le hx.1) h (Real.sqrt_nonneg _)
    rw [intervalIntegral.integral_of_le h,Real.sq_sqrt hn]
    exact setIntegral_mono_set i (Eventually.of_forall fun t => by simp only [Pi.zero_apply]; positivity)
      (sub_ae (Ioc_subset_Ioc hx.1 hy.2))
  refine ⟨K,Real.sqrt_nonneg _,fun v x y hx hy => ?_⟩
  rcases le_total x y with h|h
  · exact r v x y hx hy h
  rw [norm_sub_rev]
  exact r v y x hy hx h

theorem mean_poincare (w : Mean) {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 2 ≤ b) :
    ∃ K ≥ 0, ∀ v : H10, w.A v = 0 → ∀ x ∈ Icc a b, ‖H1.f v x‖ ≤ K * √(Qr 0 v) := by
  have hb' : 0 < b := by linarith
  obtain ⟨C,hC,h⟩ := w.bound
  obtain ⟨B,hB,k⟩ := compact_quotient ha (show a ≤ b by linarith)
  have c := one_pos.trans_le hC
  refine ⟨C*(b*B)*b,by positivity,fun v hv x hx => ?_⟩
  let z := H1.f v x / (G x : ℂ)
  have xp := ha.trans_le hx.1
  have g : (G x : ℂ) ≠ 0 := by exact_mod_cast (G_pos xp).ne'
  have u : ‖w.A ((v:H1)-z • profile)‖ ≤ C*(b*(B*√(Qr 0 v))) := by
    apply w.local_bound h
    intro y hy
    have h' : y ∈ Icc a b := ⟨ha1.trans hy.1,hy.2.trans hb⟩
    have yp := ha.trans_le h'.1
    have gy : (G y : ℂ) ≠ 0 := by exact_mod_cast (G_pos yp).ne'
    rw [H1.f_sub,H1.f_smul,profile_f yp.le,
      show H1.f v y - z*(G y:ℂ) = (G y:ℂ)*(H1.f v y/G y - z) by field_simp,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg (G_pos yp).le]
    exact mul_le_mul ((G_small yp.le).trans h'.2) (k v x y hx h') (norm_nonneg _) hb'.le
  rw [w.map_sub,hv,w.map_smul,w.profile_A,mul_one,zero_sub,norm_neg] at u
  have e : H1.f v x = z * G x := (div_mul_cancel₀ _ g).symm
  rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (G_pos xp).le]
  exact (mul_le_mul u ((G_small xp.le).trans hx.2) (G_pos xp).le (by positivity)).trans
    (le_of_eq (by ring))
end Stagnation
