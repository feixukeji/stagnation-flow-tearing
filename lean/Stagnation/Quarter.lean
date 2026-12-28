import Stagnation.Late

/-! The S^(1/4) band. First compute the asymptotic of the integrated
coefficient, independently of any estimate for the solution operator. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Stagnation
variable {P c S q T : ℝ}

def qBand (c S : ℝ) := c*S^(-(3/56):ℝ)

theorem qBand_pos (hc : 0 < c) (hs : 0 < S) : 0 < qBand c S := by
  unfold qBand; positivity

theorem qBand_k (c : ℝ) (hS : 0 < S) :
    qBand c S * S^(3/7:ℝ) = c*S^(3/8:ℝ) := by
  rw [qBand,mul_assoc,← Real.rpow_add hS]; norm_num

theorem kappa_quarter (c : ℝ) (hS : 0 < S) :
    Wave.κ S (c*S^(3/8:ℝ)) 0 = c*S^(-(1/8):ℝ) := by
  rw [Wave.κ,Wave.K,neg_zero,Real.exp_zero,mul_one,δ,Real.sqrt_eq_rpow,
    ← Real.rpow_neg hS.le, mul_left_comm,← Real.rpow_add hS]
  norm_num

theorem band_scale (hc : 0 < c) (hS : 0 < S) :
    W S * (β*qBand c S)^(2/3:ℝ) / S^(1/4:ℝ) = (β*c)^(2/3:ℝ) := by
  have hb := β_pos
  rw [qBand,← mul_assoc β,Real.mul_rpow (mul_pos hb hc).le (by positivity),
    ← Real.rpow_mul hS.le,W,mul_left_comm, mul_div_assoc,
    ← Real.rpow_add hS, ← Real.rpow_sub hS]
  norm_num

def decay (q l x : ℝ) := (β*q)^(2/3:ℝ) * l * Real.exp (-2*x/3)

theorem decay_cont (q l : ℝ) : Continuous (decay q l) := by unfold decay; fun_prop

theorem decay_int (q l T : ℝ) :
    (∫ u in (0:ℝ)..T, decay q l u) =
    (β*q)^(2/3:ℝ) * l * (3/2) * (1-Real.exp (-2*T/3)) := by
  let A := (β*q)^(2/3:ℝ)*l
  let f := fun x => -(A*(3/2))*Real.exp (-2*x/3)
  have e : ∀ x, HasDerivAt f (decay q l x) x := by
    intro x
    exact (((((hasDerivAt_id' x).const_mul (-2)).div_const 3).exp).const_mul (-(A*(3/2)))).congr_deriv
      (by unfold A decay; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => e u)
    ((decay_cont q l).intervalIntegrable _ _)]
  simp [f,A]; ring

theorem path_eq (P : ℝ) (hq : 0 < q) (x : ℝ) :
    path P q x = decay q (root P (mu (q * Real.exp (-x)))) x := by
  rw [path,rate,← mul_assoc,Real.mul_rpow (mul_pos β_pos hq).le (Real.exp_pos _).le,
    ← Real.exp_mul,show -x*(2/3:ℝ) = -2*x/3 by ring,decay]
  ring

theorem I_sandwich (hP : 0 ≤ P) (hq : 0 < q) (hT : 0 ≤ T) :
    (β*q)^(2/3:ℝ) * root P (mu q) * (3/2) * (1-Real.exp (-2*T/3)) ≤ I P q T ∧
    I P q T ≤ (β*q)^(2/3:ℝ) * root P 0 * (3/2) * (1-Real.exp (-2*T/3)) := by
  rw [← decay_int,← decay_int]
  have le : ∀ {x y u : ℝ}, x ≤ y → decay q x u ≤ decay q y u := by
    intro x y u h
    have := β_pos; unfold decay; gcongr
  have c := (path_cont hP hq).intervalIntegrable 0 T (μ := volume)
  constructor
  · refine intervalIntegral.integral_mono_on hT ((decay_cont _ _).intervalIntegrable _ _) c ?_
    intro u hu
    have ha := mul_pos hq (Real.exp_pos (-u))
    have hb := mul_le_of_le_one_right hq.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1))
    change _ ≤ path P q u
    rw [path_eq P hq]
    exact le ((root_anti hP).antitoneOn (mem_Ici.mpr (mu_pos ha).le)
      (mem_Ici.mpr (mu_pos hq).le) (mu_strict.monotoneOn (mem_Ioi.mpr ha) (mem_Ioi.mpr hq) hb))
  · refine intervalIntegral.integral_mono_on hT c ((decay_cont _ _).intervalIntegrable _ _) ?_
    intro u hu
    change path P q u ≤ _
    rw [path_eq P hq]
    have h := (mu_pos (mul_pos hq (Real.exp_pos (-u)))).le
    exact le ((root_anti hP).antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h)

theorem band_root (hP : 0 ≤ P) (hc : 0 < c) :
    Tendsto (fun S => root P (mu (qBand c S))) atTop (𝓝 (root P 0)) := by
  have h : Tendsto (qBand c) atTop (𝓝 0) := by
    have t := (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/56 by norm_num)).const_mul c
    rw [mul_zero] at t
    exact t
  have k : Continuous mu := by unfold mu; fun_prop
  have f := (k.tendsto 0).comp h
  rw [show mu 0 = 0 by simp [mu,Real.zero_rpow (by norm_num : (7/3:ℝ) ≠ 0)]] at f
  have e : Tendsto (mu ∘ qBand c) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨f,(eventually_gt_atTop 0).mono fun S hS =>
      mem_Ici.mpr (mu_pos (qBand_pos hc hS)).le⟩
  exact (root_cont hP 0 (mem_Ici.mpr le_rfl)).tendsto.comp e

theorem band_integral (hP : 0 ≤ P) (hc : 0 < c) (hT : 0 ≤ T) :
    Tendsto (fun S => W S * I P (qBand c S) T / S^(1/4:ℝ)) atTop
      (𝓝 ((β*c)^(2/3:ℝ) * root P 0 * (3/2) * (1-Real.exp (-2*T/3)))) := by
  have h := (((band_root hP hc).const_mul ((β*c)^(2/3:ℝ))).mul_const (3/2)).mul_const
    (1-Real.exp (-2*T/3))
  have e : ∀ᶠ S in atTop, (β*c)^(2/3:ℝ) * root P (mu (qBand c S)) * (3/2) *
        (1-Real.exp (-2*T/3)) ≤ W S * I P (qBand c S) T / S^(1/4:ℝ) ∧
      W S * I P (qBand c S) T / S^(1/4:ℝ) ≤
        (β*c)^(2/3:ℝ) * root P 0 * (3/2) * (1-Real.exp (-2*T/3)) := by
    filter_upwards [eventually_gt_atTop 0] with S hS
    have b := I_sandwich hP (qBand_pos hc hS) hT
    have a : Monotone (fun z : ℝ => W S * z / S^(1/4:ℝ)) :=
      fun _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (W_pos hS).le)
        (by positivity)
    rw [← band_scale hc hS]
    constructor
    · exact le_trans (le_of_eq (by dsimp; ring)) (a b.1)
    · exact le_trans (a b.2) (le_of_eq (by dsimp; ring))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (e.mono fun _ h => h.1) (e.mono fun _ h => h.2)

end Stagnation
