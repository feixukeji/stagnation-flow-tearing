import Stagnation.Equations

/-! The Sonnerup–Priest profile. Bounds from comparison with a single
exponential suffice for integrability and the peak normalization. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation

@[simp] theorem G_zero : G 0 = 0 := by simp [G]

theorem G_odd (x : ℝ) : G (-x) = -G x := by
  have e := intervalIntegral.integral_comp_neg (f := fun z : ℝ => Real.exp (z^2/2))
    (a := 0) (b := x)
  simp only [neg_sq, neg_zero] at e
  unfold G
  rw [neg_sq, e, intervalIntegral.integral_symm 0 (-x), mul_neg, neg_neg]

theorem G_deriv (x : ℝ) : HasDerivAt G (1 - x*G x) x := by
  have c : Continuous (fun z : ℝ => Real.exp (z^2/2)) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  refine ((((hd_sq x).neg.div_const 2).exp).fun_mul h).congr_deriv ?_
  unfold G
  have e : Real.exp (-(x^2)/2) * Real.exp (x^2/2) = 1 := by
    rw [← Real.exp_add, show -(x^2)/2+x^2/2=0 by ring, Real.exp_zero]
  simp only [Pi.neg_apply]
  linarith

theorem G_cont : Continuous G := continuous_iff_continuousAt.2 fun x => (G_deriv x).continuousAt
theorem G_second (x : ℝ) : HasDerivAt (deriv G) (-G x - x * deriv G x) x := by
  rw [show deriv G = fun x => 1-x*G x from funext fun t => (G_deriv t).deriv]
  exact (((hasDerivAt_id' x).mul (G_deriv x)).const_sub 1).congr_deriv (by ring)

theorem G_pos {x : ℝ} (hx : 0 < x) : 0 < G x := by
  apply mul_pos (Real.exp_pos _)
  have c : Continuous (fun z : ℝ => Real.exp (z^2/2)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hx.le (intervalIntegrable_const (c := (1:ℝ)))
    (c.intervalIntegrable 0 x) fun z _ => Real.one_le_exp (by positivity)
  exact lt_of_lt_of_le (by simpa using hx) h

theorem G_small {x : ℝ} (hx : 0 ≤ x) : G x ≤ x := by
  have c : Continuous (fun z : ℝ => Real.exp (z^2/2)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hx (c.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := Real.exp (x^2/2))) fun z hz => by
      have := hz.1; have := hz.2; gcongr
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos (-(x^2)/2)).le).trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_left_comm,
    ← Real.exp_add, show -(x^2)/2 + x^2/2 = 0 by ring, Real.exp_zero, mul_one]

theorem G_tail {x : ℝ} (hx : 0 < x) : x * G x ≤ 2 := by
  have c : Continuous (fun z : ℝ => Real.exp (z^2/2)) := by fun_prop
  have d : Continuous (fun z : ℝ => Real.exp (x*z/2)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hx.le (c.intervalIntegrable 0 x)
    (d.intervalIntegrable 0 x) fun z hz => Real.exp_le_exp.2 (by nlinarith [hz.1, hz.2])
  have e : ∫ z in (0:ℝ)..x, Real.exp (x*z/2) =
      2/x * Real.exp (x*x/2) - 2/x * Real.exp (x*0/2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => 2/x * Real.exp (x*z/2)) (fun z _ => ?_) (d.intervalIntegrable _ _)
    exact (((((hasDerivAt_id' z).const_mul x).div_const 2).exp).const_mul (2/x)).congr_deriv
      (by field_simp)
  rw [e, mul_zero, zero_div, Real.exp_zero] at h
  unfold G
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x * Real.exp (-(x^2)/2))).trans ?_
  have j : Real.exp (-(x^2)/2) * Real.exp (x*x/2) = 1 := by
    rw [← Real.exp_add, show -(x^2)/2+x*x/2=0 by ring, Real.exp_zero]
  field_simp
  rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith [Real.exp_pos (-(x^2/2))]

theorem G_bound {x : ℝ} (hx : 0 ≤ x) : (1 + x) * |G x| ≤ 4 := by
  rcases hx.eq_or_lt with rfl|h
  · simp
  rw [abs_of_pos (G_pos h)]
  have g := G_tail h
  have : G x ≤ 2 := by
    rcases le_total x 1 with hl|hl
    · linarith [G_small h.le]
    nlinarith [G_pos h]
  linarith

theorem G_sq_integrable : IntegrableOn (fun x => G x ^ 2) (Ioi 0) := by
  have := sq_intA (memLp_of_bound G_cont fun _ hx => G_bound hx)
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using this

set_option maxHeartbeats 700000 in
theorem J_pos : 0 < J := by
  have h := integral_nonneg (μ := μp) (fun x => sq_nonneg (G x))
  unfold J
  refine lt_of_le_of_ne h fun e => ?_
  have a := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (G x)) G_sq_integrable).1 e.symm
  have : (fun x => G x ^ 2) =ᵐ[μp] (fun _ => 0) := a
  exact (sq_pos_of_pos (G_pos one_pos)).ne
    (H1_real_eq this)
where
  H1_real_eq (e : (fun x => G x ^ 2) =ᵐ[μp] (fun _ => 0)) : 0 = G 1 ^ 2 :=
    (Measure.eqOn_open_of_ae_eq (μ := volume) (U := Ioi (0:ℝ)) e isOpen_Ioi (show ContinuousOn (fun x => G x ^ 2) (Ioi 0) from (G_cont.pow 2).continuousOn)
      continuousOn_const (mem_Ioi.2 one_pos)).symm

theorem G_max : ∃ x > 0, IsGreatest (range G) (G x) := by
  let R := 1 + 2 / G 1
  have h := G_pos one_pos
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 R).Nonempty from ⟨1,one_pos.le,hR⟩) G_cont.continuousOn
  have g : G 1 ≤ G x := hm ⟨one_pos.le,hR⟩
  have xp : 0 < x := hx.1.lt_of_ne (by intro e; rw [← e,G_zero] at g; linarith)
  refine ⟨x,xp,mem_range_self _,?_⟩
  rintro _ ⟨y,rfl⟩
  rcases lt_or_ge y 0 with h'|h'
  · have := G_pos (neg_pos.2 h')
    rw [G_odd] at this; linarith
  rcases le_or_gt y R with hy|hy
  · exact hm ⟨h',hy⟩
  have h2 : 2 / G 1 < y := lt_trans (by unfold R; linarith) hy
  rw [div_lt_iff₀ h] at h2
  have yp : 0 < y := by linarith
  exact le_of_mul_le_mul_left (by nlinarith [G_tail yp]) yp

theorem β_pos : 0 < β := by
  obtain ⟨x,hx,hm⟩ := G_max
  rw [β,hm.csSup_eq]; exact inv_pos.mpr (G_pos hx)

theorem F_deriv (x : ℝ) : HasDerivAt F (β - x * F x) x :=
  ((G_deriv x).const_mul β).congr_deriv (by unfold F; ring)

theorem steady (x : ℝ) : deriv (deriv F) x + deriv (fun x => x * F x) x = 0 := by
  have d := (hasDerivAt_id' x).fun_mul (F_deriv x)
  have h : HasDerivAt (deriv F) (-(1 * F x + x * (β - x * F x))) x := by
    rw [show deriv F = fun z => β - z*F z from funext fun z => (F_deriv z).deriv]
    exact d.const_sub β
  rw [h.deriv, d.deriv]; ring
end Stagnation
