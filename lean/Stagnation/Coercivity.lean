import Stagnation.Mean

/-! Uniform outer coercivity after projecting away the neutral direction.
The constant is independent of the wave number, including at zero. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation

private theorem block {R : ℝ} (hR : 0 ≤ R) (C : ℝ) :
    Integrable ((Ioc 0 R).indicator (fun _ => C)) μp ∧
    (∫ x in Ioi (0:ℝ), (Ioc 0 R).indicator (fun _ => C) x) = R*C := by
  constructor
  · apply Integrable.integrableOn
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const
      (by simp : volume (Ioc 0 R) ≠ ⊤))
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_sub,
    ← intervalIntegral.integral_of_le hR,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem Q0_nonneg (v : H10) : 0 ≤ Qr 0 v := by simpa using Qr_ge 0 v

theorem Vq_bound (w : Mean) : ∃ C ≥ 0, ∀ v : H10, w.A v = 0 →
    Vq v ≤ 1/2*‖H1.d v‖^2 + C*Qr 0 v := by
  obtain ⟨R,hR,hv⟩ := V_negative
  have r : 0 ≤ R := by linarith
  obtain ⟨K,hK,h⟩ := mean_poincare w (show (0:ℝ) < 1/8 by norm_num) (by norm_num) hR
  refine ⟨R*11*K^2,by positivity,fun v hz => ?_⟩
  have q := Q0_nonneg v
  let A := 11*(1/8)*‖H1.d v‖^2
  let B := 11*K^2*Qr 0 v
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨ia,ea⟩ := block (by norm_num : (0:ℝ) ≤ 1/8) A
  obtain ⟨ib,eb⟩ := block r B
  have e : Vq v ≤ (1/8)*A + R*B := by
    rw [← ea,← eb,← integral_add ia ib]
    refine integral_mono_ae (Vq_integrable _) (ia.add ib) (ae_μp fun x hx => ?_)
    simp only [Pi.add_apply]
    have p : V x * ‖H1.f v x‖^2 ≤ 11*‖H1.f v x‖^2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (V_le hx.le)) (sq_nonneg _)
    by_cases h1 : x ≤ 1/8
    · rw [indicator_of_mem (show x ∈ Ioc 0 (1/8:ℝ) from ⟨hx,h1⟩),
        indicator_of_mem (show x ∈ Ioc 0 R from ⟨hx,by linarith⟩)]
      have m := H1.f_sub_zero_le v hx.le
      rw [mem_H10.mp v.2,sub_zero] at m
      have n := pow_le_pow_left₀ (norm_nonneg _) m 2
      rw [mul_pow,Real.sq_sqrt hx.le] at n
      unfold A
      linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖H1.d v‖)]
    rw [indicator_of_notMem (show x ∉ Ioc 0 (1/8:ℝ) from fun t => h1 t.2),zero_add]
    by_cases h2 : x ≤ R
    · rw [indicator_of_mem (show x ∈ Ioc 0 R from ⟨hx,h2⟩)]
      have n := pow_le_pow_left₀ (norm_nonneg _) (h v hz x ⟨le_of_not_ge h1,h2⟩) 2
      rw [mul_pow,Real.sq_sqrt q] at n
      unfold B; linarith
    rw [indicator_of_notMem (show x ∉ Ioc 0 R from fun t => h2 t.2)]
    exact mul_nonpos_of_nonpos_of_nonneg (hv x (le_of_not_ge h2)).le (sq_nonneg _)
  unfold A B at e
  linarith [sq_nonneg ‖H1.d v‖]

theorem derivative_coercive (w : Mean) : ∃ C ≥ 1, ∀ v : H10, w.A v = 0 →
    ‖H1.d v‖^2 ≤ C * Qr 0 v := by
  obtain ⟨C,hC,h⟩ := Vq_bound w
  refine ⟨2+2*C,by linarith,fun v h0 => ?_⟩
  have k : Qr 0 v = ‖H1.d v‖^2 - Vq v := by simp [Qr,nk2]
  linarith [h v h0]

/-- First estimate of the outer lemma, in the normalization A(G)=1. -/
theorem outer_coercive (w : Mean) : ∃ c > 0, ∀ (k : ℝ) (a : ℂ) (v : H10), w.A v = 0 →
    c * (k^2 * ‖a‖^2 + nk2 k v) ≤ Qr k ((v:H1) + a • profile) := by
  obtain ⟨D,hD,h⟩ := derivative_coercive w
  obtain ⟨B,hB,b⟩ := w.bound
  let C := D + B^2 + (1+B*‖H1.toL2 profile‖)^2
  have hd := one_pos.trans_le hD
  have hb := one_pos.trans_le hB
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C⁻¹,by positivity,fun k a v hv => ?_⟩
  let u := (v:H1) + a • profile
  have e : w.A u = a := by
    have eq := w.map_sub u (a • profile)
    rw [show u - a • profile = (v:H1) by unfold u; abel,hv,w.map_smul,w.profile_A,mul_one] at eq
    exact sub_eq_zero.mp eq.symm
  have aa : ‖a‖ ≤ B*‖H1.toL2 u‖ := e ▸ w.mass_bound b u
  have vv : ‖H1.toL2 v‖ ≤ (1+B*‖H1.toL2 profile‖)*‖H1.toL2 u‖ := by
    have t : H1.toL2 v = H1.toL2 u - a • H1.toL2 profile := by
      simp [u]
    rw [t]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    linarith [mul_le_mul_of_nonneg_right aa (norm_nonneg (H1.toL2 profile))]
  have f : Qr k u = Qr 0 v + k^2*‖H1.toL2 u‖^2 := by
    rw [← Q_trace_cancel (v:H1) (mem_H10.mp v.2) a]
    change Qr k u = Qr 0 u + _
    unfold Qr nk2; ring
  have g : ‖a‖^2 + ‖H1.toL2 v‖^2 ≤ C * ‖H1.toL2 u‖^2 := by
    have a' := pow_le_pow_left₀ (norm_nonneg _) aa 2
    have v' := pow_le_pow_left₀ (norm_nonneg _) vv 2
    rw [mul_pow] at a' v'
    unfold C
    linarith [mul_nonneg hd.le (sq_nonneg ‖H1.toL2 u‖)]
  have dc : D ≤ C := by unfold C; linarith [sq_nonneg B,sq_nonneg (1+B*‖H1.toL2 profile‖)]
  have dv := (h v hv).trans (mul_le_mul_of_nonneg_right dc (Q0_nonneg v))
  rw [inv_mul_le_iff₀ hc]
  change _ ≤ C * Qr k u
  rw [f,nk2]
  linarith [mul_le_mul_of_nonneg_left g (sq_nonneg k)]

end Stagnation
