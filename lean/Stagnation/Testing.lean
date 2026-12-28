import Stagnation.Motion

/-! Recover the Eulerian test integrals from the full-line forms. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

variable {t S k : ℝ} {φ : ℝ → ℂ}

theorem Good.lap (p : Good φ) (b : ℝ) : Good (L b φ) :=
  ⟨(contDiff_const.mul p.1).sub p.dd.dd.1,
    (p.2.mul_left (f := fun _ => (b:ℂ)^2)).sub p.dd.dd.2⟩

theorem probe_d (p : Good φ) (t : ℝ) :
    H1R.d (probe p t) = (Real.exp (-t):ℂ) • H1R.toL (probe p.dd t) := by
  apply Lp.ext
  filter_upwards [probe_dx p t,probe_val p.dd t,
    Lp.coeFn_smul (Real.exp (-t):ℂ) (H1R.toL (probe p.dd t))] with x a b e
  rw [a,e,Pi.smul_apply,b,smul_eq_mul]
  unfold pull; ring

def dual (S k t : ℝ) (p : Good φ) (s : ℝ) : H1R :=
    (c S k (clock s):ℂ) • probe p t - (Real.exp (-t):ℂ)^2 • probe p.dd.dd t

theorem dual_cont (S k t : ℝ) (p : Good φ) : Continuous (dual S k t p) := by
  unfold dual
  exact ((Complex.continuous_ofReal.comp ((c_cont S k).comp clock_cont)).smul
    continuous_const).sub continuous_const

theorem dual_eq (S k t : ℝ) (p : Good φ) (s : ℝ) (u : H1R) :
    ip0 u (dual S k t p s) = scaledIP (c S k (clock s)) u (probe p t) := by
  have d := H1R.ibp_inner (probe p.dd t) u
  rw [probe_d p.dd,inner_smul_right] at d
  unfold ip0 dual scaledIP
  rw [ip1,ip0,probe_d p,map_sub,map_smul,map_smul,inner_sub_right,
    inner_smul_right,inner_smul_right,inner_smul_right]
  linear_combination -(Real.exp (-t):ℂ) * d

theorem exp_scale (t : ℝ) : (Real.exp (2*t):ℂ) * (Real.exp (-t):ℂ)^2 = 1 := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Real.exp_nat_mul,← Real.exp_add]
  norm_num

theorem dual_diag (S k : ℝ) (p : Good φ) (ht : 0 ≤ t) :
    (Real.exp (2*t):ℂ) • dual S k t p t = probe (p.lap (κ S k t)) t := by
  apply H1R.toL_injective
  rw [dual,c_eq S k ht,smul_sub,smul_smul,smul_smul,exp_scale,one_smul]
  rw [show (Real.exp (2*t):ℂ)*((↑((κ S k t * Real.exp (-t))^2)):ℂ) = (κ S k t:ℂ)^2 by
    rw [Complex.ofReal_pow,Complex.ofReal_mul,mul_pow,mul_left_comm,exp_scale,mul_one]]
  rw [map_sub,map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub ((κ S k t:ℂ)^2 • H1R.toL (probe p t)) (H1R.toL (probe p.dd.dd t)),
    Lp.coeFn_smul ((κ S k t:ℂ)^2) (H1R.toL (probe p t)),probe_val p t,probe_val p.dd.dd t,
    probe_val (p.lap (κ S k t)) t] with x a b c d e
  rw [a,Pi.sub_apply,b,Pi.smul_apply,smul_eq_mul,c,d,e]
  simp only [pull,L,map_sub,map_mul,map_pow,Complex.conj_ofReal]
  ring

theorem physicalLap_probe (S k : ℝ) (p : Good φ) (ht : 0 ≤ t) (u : H1R) :
    physicalLap S k t (probe p t) u = ip0 (probe (p.lap (κ S k t)) t) u := by
  have e := congrArg (starRingEnd ℂ) (dual_eq S k t p t u)
  simp only [scaledIP,ip0,ip1,map_add,map_mul,inner_conj_symm,Complex.conj_ofReal] at e
  rw [← dual_diag S k p ht,ip0,map_smul,inner_smul_left,Complex.conj_ofReal,e]
  rfl

theorem physicalLap_dual (S k : ℝ) (p : Good φ) (ht : 0 ≤ t) (u : H1R) :
    (Real.exp (2*t):ℂ) * physicalLap S k t (dual S k t p t) u =
      physicalLap S k t (probe (p.lap (κ S k t)) t) u := by
  rw [← dual_diag S k p ht]
  simp only [physicalLap,scaledIP,ip0,ip1,map_smul,inner_smul_left,Complex.conj_ofReal]
  ring

def pulled (t : ℝ) (u : H1R) (x : ℝ) := H1R.toL u (Real.exp t*x)

theorem test_eq (t : ℝ) (u : H1R) (φ : ℝ → ℂ) :
    test (pulled t u) φ =
    ∫ x, H1R.toL u x * ((Real.exp (-t):ℂ) * φ (Real.exp (-t)*x)) := by
  have d := Measure.integral_comp_mul_left
    (fun x => H1R.toL u x * ((Real.exp (-t):ℂ) * φ (Real.exp (-t)*x))) (Real.exp t)
  rw [abs_of_pos (by positivity : 0 < (Real.exp t)⁻¹)] at d
  have e : Real.exp (-t)*Real.exp t = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have q : (∫ x, H1R.toL u (Real.exp t*x) *
        ((Real.exp (-t):ℂ)*φ (Real.exp (-t)*(Real.exp t*x)))) =
        (Real.exp t)⁻¹ • test (pulled t u) φ := by
    rw [test, ← integral_smul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [pulled]
    rw [← mul_assoc (Real.exp (-t)),e,one_mul,Complex.real_smul,Real.exp_neg]
    ring
  exact smul_right_injective ℂ (inv_ne_zero (Real.exp_pos t).ne') (q.symm.trans d)

theorem test_congr {a b : ℝ → ℂ} (h : a =ᵐ[volume] b) (φ : ℝ → ℂ) :
    test a φ = test b φ :=
  integral_congr_ae (h.mono fun x hx => by simp only [hx])

theorem test_ip (t : ℝ) (u : H1R) (p : Good φ) :
    test (pulled t u) φ = ip0 (probe p t) u := by
  rw [test_eq,ip0,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_val p t] with x a
  simp only [RCLike.inner_apply,a,pull,pow_one,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]

theorem test_lap (S k : ℝ) (ht : 0 ≤ t) (u : H1R) (p : Good φ) :
    test (pulled t u) (L (κ S k t) φ) = physicalLap S k t (probe p t) u := by
  rw [physicalLap_probe S k p ht]
  exact test_ip _ _ _

end Stagnation.Wave
