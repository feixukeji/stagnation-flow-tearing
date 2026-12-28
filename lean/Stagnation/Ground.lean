import Stagnation.Potential

/-! Ground state factorization on the half-line. Adapted from Tearing/Outer.lean
(Apache 2.0). The underlying profile here is in L² and has no positive
far-field limit, so the Prof hypotheses do not apply. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section
namespace Stagnation
local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem logD_le {x : ℝ} (hx : 0 < x) : |logD x| ≤ 10 * (1 + 1 / x) := by
  apply (logD_bound hx).trans
  rw [mul_add, ← mul_div_assoc]; linarith

theorem V_le {x : ℝ} (hx : 0 ≤ x) : |V x| ≤ 11 := by
  rcases hx.eq_or_lt with rfl|h
  · norm_num [V]
  have e := ddG_le h
  rw [V_mul x h,abs_neg,abs_mul,abs_of_pos (G_pos h)] at e
  exact le_of_mul_le_mul_right e (G_pos h)

def Q (k : ℝ) (ψ χ : H1) : ℂ :=
  ipk k ψ χ - ⟪H1.toL2 χ, mulL V (H1.toL2 ψ)⟫

set_option maxHeartbeats 1000000 in
/-- the identity on `[a,X]` -/
theorem ground_state_Icc (v : H1) {a X : ℝ} (ha : 0 < a) (haX : a ≤ X) :
    ∫ x in a..X, ‖H1.d v x - logD x * H1.f v x‖ ^ 2 =
      (∫ x in a..X, (‖H1.d v x‖ ^ 2 - V x * ‖H1.f v x‖ ^ 2)) - logD X * ‖H1.f v X‖ ^ 2 +
        logD a * ‖H1.f v a‖ ^ 2 := by
  have hX : 0 < X := ha.trans_le haX
  have hg' : ContinuousOn (fun x => -V x - logD x ^ 2) (Icc a X) := by
    intro x hx
    have := (logD_deriv (ha.trans_le hx.1)).continuousAt
    exact (V_cont.continuousAt.neg.sub (this.pow 2)).continuousWithinAt
  have hgc : ContinuousOn logD (Icc a X) := fun x hx =>
    (logD_deriv (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have dd : Integrable (fun t => conj (H1.d v t) * H1.f v t + conj (H1.f v t) * H1.d v t) μp :=
    ((H1.memLp_conj (L2.memLp _)).integrable_mul (H1.f_memLp v)).add
      ((H1.memLp_conj (H1.f_memLp v)).integrable_mul (L2.memLp _))
  have key := ftc_mul (U := fun x => (logD x : ℂ)) (V := fun x => conj (H1.f v x) * H1.f v x)
    (u := fun x => ((-V x - logD x ^ 2 : ℝ) : ℂ))
    (v := fun t => conj (H1.d v t) * H1.f v t + conj (H1.f v t) * H1.d v t) haX
    (fun x hx => by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hgc.mono (Icc_subset_Icc_right hx.2)) (fun t ht => logD_deriv (ha.trans ht.1))]
      · push_cast; ring
      · exact (hg'.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable)
    (fun x hx => H1.sq_ftc v ha.le hx.1)
    (Complex.continuous_ofReal.comp_continuousOn (by rw [uIcc_of_le haX]; exact hg')).intervalIntegrable
    (intInt_sub dd ha.le hX.le)
  have e : ∀ w : ℂ, conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    intro w; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- take real parts
  have i1 : IntervalIntegrable (fun x => ‖H1.d v x‖ ^ 2 - V x * ‖H1.f v x‖ ^ 2) volume a X := by
    have a1 : Integrable (fun x => ‖H1.d v x‖ ^ 2) μp := (L2.memLp _).norm.integrable_sq
    have a1' : IntervalIntegrable (fun x => ‖H1.d v x‖ ^ 2) volume a X :=
      ⟨a1.mono_measure (Measure.restrict_mono (Ioc_sub' ha.le) le_rfl),
       a1.mono_measure (Measure.restrict_mono (Ioc_sub' hX.le) le_rfl)⟩
    exact a1'.sub ((V_cont.mul ((H1.f_continuous v).norm.pow 2)).intervalIntegrable _ _)
  have i2 : IntervalIntegrable (fun x => ((-V x - logD x ^ 2 : ℝ) : ℂ) * (conj (H1.f v x) * H1.f v x) +
      (logD x : ℂ) * (conj (H1.d v x) * H1.f v x + conj (H1.f v x) * H1.d v x)) volume a X := by
    refine IntervalIntegrable.add ?_ ?_
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le haX]
      exact (Complex.continuous_ofReal.comp_continuousOn hg').mul
        ((Complex.continuous_conj.comp (H1.f_continuous v)).mul (H1.f_continuous v)).continuousOn
    · exact (intInt_sub dd ha.le hX.le).continuousOn_mul
        (Complex.continuous_ofReal.comp_continuousOn (by rw [uIcc_of_le haX]; exact hgc))
  have pt : ∀ x, ((‖H1.d v x - logD x * H1.f v x‖ ^ 2 : ℝ) : ℂ) =
      ((‖H1.d v x‖ ^ 2 - V x * ‖H1.f v x‖ ^ 2 : ℝ) : ℂ) -
      (((-V x - logD x ^ 2 : ℝ) : ℂ) * (conj (H1.f v x) * H1.f v x) +
      (logD x : ℂ) * (conj (H1.d v x) * H1.f v x + conj (H1.f v x) * H1.d v x)) := by
    intro x
    push_cast
    have e1 := e (H1.d v x - logD x * H1.f v x)
    have e2 := e (H1.d v x)
    have e3 := e (H1.f v x)
    push_cast at e1 e2 e3
    rw [← e1, ← e2, ← e3, map_sub, map_mul, Complex.conj_ofReal]; ring
  have : ((∫ x in a..X, ‖H1.d v x - logD x * H1.f v x‖ ^ 2 : ℝ) : ℂ) =
      (((∫ x in a..X, (‖H1.d v x‖ ^ 2 - V x * ‖H1.f v x‖ ^ 2)) - logD X * ‖H1.f v X‖ ^ 2 +
        logD a * ‖H1.f v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [pt]
    have i1' : IntervalIntegrable (fun x => ((‖H1.d v x‖ ^ 2 - V x * ‖H1.f v x‖ ^ 2 : ℝ) : ℂ))
        volume a X := ⟨i1.1.ofReal, i1.2.ofReal⟩
    rw [intervalIntegral.integral_sub i1' i2, ← key, intervalIntegral.integral_ofReal, e, e]
    push_cast; ring
  exact_mod_cast this

/-- real potential term `∫ V |ψ|²` -/
def Vq (ψ : H1) : ℝ := ∫ x in Ioi (0:ℝ), V x * ‖H1.f ψ x‖ ^ 2

theorem Vq_integrable (ψ : H1) : Integrable (fun x => V x * ‖H1.f ψ x‖ ^ 2) μp := by
  obtain ⟨K, hK⟩ := bddV.bdd
  refine Integrable.bdd_mul (c := K) (H1.f_memLp ψ).norm.integrable_sq bddV.meas ?_
  exact ae_μp fun x hx => by rw [Real.norm_eq_abs]; exact hK x hx

theorem inner_V_self (ψ : H1) : ⟪H1.toL2 ψ, mulL V (H1.toL2 ψ)⟫ = (Vq ψ : ℂ) := by
  rw [mulL_add_inner bddV, Vq, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [H1.ae_eq ψ] with x hx
  rw [hx, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- the quadratic form `Q(ψ)` as a real number -/
def Qr (k : ℝ) (ψ : H1) : ℝ := nk2 k ψ - Vq ψ

theorem Qs_self (k : ℝ) (ψ : H1) : Q k ψ ψ = (Qr k ψ : ℂ) := by
  unfold Q Qr; rw [ipk_self, inner_V_self]; push_cast; ring

/-- identity part: `Q(v) = ∫ F² |(v/F)'|² + k² ‖v‖²` on `H¹₀`, where
`F² |(v/F)'|² = |v' - (F'/F) v|²`. -/
theorem ground_state (k : ℝ) (v : H10) :
    IntegrableOn (fun x => ‖H1.d (v:H1) x - logD x * H1.f (v:H1) x‖ ^ 2) (Ioi 0) ∧
    Qr k v = (∫ x in Ioi (0:ℝ), ‖H1.d (v:H1) x - logD x * H1.f (v:H1) x‖ ^ 2) +
      k ^ 2 * ‖H1.toL2 (v:H1)‖ ^ 2 := by
  set h : ℝ → ℝ := fun x => ‖H1.d (v:H1) x‖ ^ 2 - V x * ‖H1.f (v:H1) x‖ ^ 2 with hh
  have ih : Integrable h μp := (L2.memLp _).norm.integrable_sq.sub (Vq_integrable v)
  have hI : ∫ x in Ioi (0:ℝ), h x = ‖H1.d (v:H1)‖ ^ 2 - Vq v := by
    rw [L2.norm_sq, Vq, ← integral_sub (L2.memLp _).norm.integrable_sq (Vq_integrable v)]
  let a : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  let b : ℕ → ℝ := fun n => (n:ℝ) + 1
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have hab : ∀ n, a n ≤ b n := fun n => by
    have : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact (div_le_one (by positivity)).2 this |>.trans this
  have ta : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tb : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcov : AECover μp atTop fun n => Ioc (a n) (b n) := by
    have h1 : AECover μp atTop fun n => Ioi (a n) :=
      aecover_Ioi_of_Ioi ta
    have h2 : AECover μp atTop fun n => Iic (b n) := aecover_Iic tb
    exact h1.inter h2
  set res : ℝ → ℝ := fun x => ‖H1.d (v:H1) x - logD x * H1.f (v:H1) x‖ ^ 2 with hG
  have hlim1 : Tendsto (fun n => ∫ x in Ioc (a n) (b n), h x ∂μp) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), h x)) := hcov.integral_tendsto_of_countably_generated ih
  have hres : ∀ n (φ : ℝ → ℝ), ∫ x in Ioc (a n) (b n), φ x ∂μp = ∫ x in (a n)..(b n), φ x := by
    intro n φ
    rw [intervalIntegral.integral_of_le (hab n), Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_sub' (ha0 n).le)]
  have hgb : Tendsto (fun n => logD (b n) * ‖H1.f (v:H1) (b n)‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * (10:ℝ) * ‖H1.f (v:H1) (b n)‖ ^ 2) atTop (𝓝 0) := by
      have := (((H1.f_tendsto (v:H1)).comp tb).norm.pow 2).const_mul (2 * (10:ℝ))
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) h1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    have hb1 : 1 ≤ b n := by
      have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); simp only [b]; linarith
    refine (logD_le (one_pos.trans_le hb1)).trans ?_
    have h2 : 1 / b n ≤ 1 := (div_le_one (one_pos.trans_le hb1)).2 hb1
    have h3 : 0 < 10 := by norm_num
    nlinarith
  have hga : Tendsto (fun n => logD (a n) * ‖H1.f (v:H1) (a n)‖ ^ 2) atTop (𝓝 0) := by
    set ψ2 : ℝ → ℝ := (Ioi (0:ℝ)).indicator fun x => ‖H1.d (v:H1) x‖ ^ 2 with hψ
    have hi : Integrable ψ2 volume := by
      rw [hψ, integrable_indicator_iff measurableSet_Ioi]
      exact (L2.memLp _).norm.integrable_sq
    have hcont := intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable (a := a) (b := b)) 0
    have h1 : Tendsto (fun n => 2 * (10:ℝ) * ∫ t in (0:ℝ)..(a n), ψ2 t) atTop (𝓝 0) := by
      have := ((hcont.tendsto 0).comp ta).const_mul (2 * (10:ℝ))
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) h1
    have hn := ha0 n
    have ha1 : a n ≤ 1 := by
      refine (div_le_one (by positivity)).2 ?_
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h2 := sq_le_of_H10 v hn.le
    have h3 : ∫ t in Ioc (0:ℝ) (a n), ‖H1.d (v:H1) t‖ ^ 2 = ∫ t in (0:ℝ)..(a n), ψ2 t := by
      rw [intervalIntegral.integral_of_le hn.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        (indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht.1) (fun x => ‖H1.d (v:H1) x‖ ^ 2)).symm
    rw [h3] at h2
    have h4 : 0 ≤ ∫ t in (0:ℝ)..(a n), ψ2 t := by
      rw [← h3]; exact integral_nonneg fun _ => sq_nonneg _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    have h5 : 0 < 10 := by norm_num
    calc |logD (a n)| * ‖H1.f (v:H1) (a n)‖ ^ 2 ≤ 10 * (1 + 1 / a n) *
          (a n * ∫ t in (0:ℝ)..(a n), ψ2 t) := by gcongr; exact logD_le hn
      _ = 10 * (a n + 1) * ∫ t in (0:ℝ)..(a n), ψ2 t := by field_simp
      _ ≤ 10 * 2 * ∫ t in (0:ℝ)..(a n), ψ2 t := by gcongr; linarith
      _ = _ := by ring
  have hGlim : Tendsto (fun n => ∫ x in Ioc (a n) (b n), res x ∂μp) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), h x)) := by
    have := (hlim1.sub hgb).add hga
    simp only [sub_zero, add_zero] at this
    refine this.congr fun n => ?_
    rw [hres, hres, ground_state_Icc (v:H1) (ha0 n) (hab n)]
  have hGm : AEStronglyMeasurable res μp := by
    have hgm : AEStronglyMeasurable logD μp :=
      ContinuousOn.aestronglyMeasurable (fun x (hx : 0 < x) =>
        (logD_deriv hx).continuousAt.continuousWithinAt) measurableSet_Ioi
    exact (((L2.memLp _).aestronglyMeasurable.sub
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hgm).mul
        (H1.f_continuous _).aestronglyMeasurable)).norm.pow 2)
  have hGi : Integrable res μp := by
    refine hcov.integrable_of_integral_tendsto_of_nonneg_ae (∫ x in Ioi (0:ℝ), h x) (fun n => ?_)
      (Eventually.of_forall fun _ => sq_nonneg _) hGlim
    -- integrability on each piece
    have h1 : MemLp (fun x => H1.d (v:H1) x - logD x * H1.f (v:H1) x) 2 (volume.restrict (Ioc (a n) (b n))) := by
      have hc1 : ContinuousOn (fun x => (logD x : ℂ) * H1.f (v:H1) x) (Icc (a n) (b n)) :=
        (Complex.continuous_ofReal.comp_continuousOn (fun x (hx : x ∈ Icc (a n) (b n)) =>
          (logD_deriv ((ha0 n).trans_le hx.1)).continuousAt.continuousWithinAt :
            ContinuousOn logD (Icc (a n) (b n)))).mul
          (H1.f_continuous _).continuousOn
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
      have h2 : MemLp (fun x => (logD x : ℂ) * H1.f (v:H1) x) 2 (volume.restrict (Ioc (a n) (b n))) :=
        MemLp.of_bound ((hc1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) K
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx =>
            hK x (Ioc_subset_Icc_self hx)))
      exact (memLp_Ioc (L2.memLp _) (ha0 n).le).sub h2
    have h3 := h1.norm.integrable_sq
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_sub' (ha0 n).le)]
    exact h3
  refine ⟨hGi, ?_⟩
  have := tendsto_nhds_unique hGlim (hcov.integral_tendsto_of_countably_generated hGi)
  rw [← this, hI]; unfold Qr nk2; ring

/-- `Q ≥ k² ‖v‖²` on `H¹₀`. -/
theorem Qr_ge (k : ℝ) (v : H10) : k ^ 2 * ‖H1.toL2 (v:H1)‖ ^ 2 ≤ Qr k v := by
  rw [(ground_state k v).2]
  have : 0 ≤ ∫ x in Ioi (0:ℝ), ‖H1.d (v:H1) x - logD x * H1.f (v:H1) x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

theorem Vq_abs_le (ψ : H1) : |Vq ψ| ≤ 11 * ‖H1.toL2 ψ‖ ^ 2 := by
  rw [H1.norm_toL2_sq, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((H1.f_memLp ψ).norm.integrable_sq.const_mul 11) ?_
  refine ae_μp fun x hx => ?_
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_norm]
  exact mul_le_mul_of_nonneg_right (V_le hx.le) (sq_nonneg _)

/-- coercivity: `Q(v) ≥ k²/(k²+C) ‖v‖_k²` on `H¹₀`. -/
theorem Qr_coercive {k : ℝ} (hk : 0 < k) (v : H10) :
    k ^ 2 / (k ^ 2 + 11) * nk2 k v ≤ Qr k v := by
  have h1 := Qr_ge k v
  have h2 := (abs_le.1 (Vq_abs_le (v:H1))).2
  have hC := (by norm_num : (0:ℝ)<11)
  have h3 : Qr k v = nk2 k v - Vq v := rfl
  have hk2 : 0 < k ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end Stagnation
