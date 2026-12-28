import Stagnation.Early2.Kernel

/-! Parameters and bounds on the short trial. The initial flux exp(-kx)
has unit trace and exact squared energy k. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Early2
variable {P S K t u k s : ℝ}

def data (k : ℝ) : Tear := (⟨E k,Submodule.mem_top⟩,0)

structure Scale (S K t k : ℝ) : Prop where
  S0 : 0 < S
  K0 : 0 < K
  t0 : 0 < t
  k0 : 0 < k
  k1 : k ≤ 1
  sheet_eq : sheet S K = k
  phase : t*K*k^2 = 1
  visc : t ≤ k^4

def trialK (S t : ℝ) := Real.sqrt S * (tau S t)^(-(1/3):ℝ)

theorem trial_scale (hs : 0 < S) (ht : 0 ≤ t) (hw : W S*t ≤ 1) (hu : 1 ≤ tau S t) :
    Scale S (trialK S t) t (tau S t ^ (-(1/3):ℝ)) := by
  have p := one_pos.trans_le hu
  have q : 0 < t := pos_of_mul_pos_right p (Real.sqrt_nonneg S)
  have e : sheet S (trialK S t) = tau S t ^ (-(1/3):ℝ) := by
    rw [sheet,trialK,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs).ne']
  have g : tau S t * (tau S t ^ (-(1/3):ℝ))^3 = 1 := by
    rw [← Real.rpow_mul_natCast p.le]
    norm_num [Real.rpow_neg p.le,p.ne']
  have j : t*trialK S t*(tau S t ^ (-(1/3):ℝ))^2 = 1 := by
    rw [mul_comm t,← sheet_tau hs (trialK S t) t,e]
    linarith only [g]
  have kp : 0 < trialK S t := by unfold trialK; positivity
  refine ⟨hs,kp,q,by positivity,
    (Real.rpow_le_rpow_of_exponent_le hu (by norm_num : -(1/3:ℝ) ≤ 0)).trans
      (Real.rpow_zero _).le,e,j,?_⟩
  have v := visc_low hs kp ht hw (by rw [e,mul_comm,g])
  have f := mul_le_mul_of_nonneg_right v
    (show 0 ≤ (tau S t ^ (-(1/3):ℝ))^4 by positivity)
  linarith only [f,congrArg (fun z => t*z^2) j]

namespace Scale
variable (h : Scale S K t k)
include h

theorem time_le : t ≤ 1 := h.visc.trans (pow_le_one₀ h.k0.le h.k1)

theorem upper (hu : u ∈ Icc 0 t) : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans h.time_le⟩

theorem clock_mem (hu : u ∈ Icc 0 t) : clock u ∈ Icc 0 (clock 1) :=
  ⟨clock_nonneg hu.1,clock_mono (h.upper hu).2⟩

theorem c_le (s : ℝ) : c S K s ≤ k^2 := by
  rw [c_sheet,h.sheet_eq]
  exact pow_le_pow_left₀ (mul_nonneg h.k0.le (sq_nonneg _))
    (mul_le_of_le_one_right h.k0.le (pow_le_one₀ (r_pos _).le (r_le _))) _

theorem c_ini : c S K 0 = k^2 := by simp [c_sheet,h.sheet_eq,r,time]

theorem total_ini : total S K 0 (data k) = k := by
  have a : en (c S K 0) (data k).1 = k := by rw [h.c_ini]; exact E_phys h.k0
  rw [total,a]
  simp [data,en]

theorem data_energy : energy potential S K 0 (data k) ≤ 1 + Grow.potSize := by
  have a : (⟪H1.toL2 (E k),pot 0 (H1.toL2 (E k))⟫_ℂ).re = Vq (E k) := by
    have b : pot 0 = mulL V := by
      rw [← mul_q]
      congr 1
      funext x
      simp [q,r,time]
    rw [b,inner_V_self,Complex.ofReal_re]
  have v := Grow.potential_bound (E k) (c := 1) (fun x hx => by
    rw [E_f h.k0 hx.le,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos h.k0 hx).le)))
  rw [energy_eq,h.total_ini]
  change k - (⟪H1.toL2 (E k),pot 0 (H1.toL2 (E k))⟫_ℂ).re ≤ _
  linarith only [a,h.k1,(abs_le.mp v).1]

theorem ksq : k^2 ∈ Ioc (0:ℝ) 1 :=
  ⟨pow_pos h.k0 2,pow_le_one₀ h.k0.le h.k1⟩

theorem rate (hu : u ∈ Icc 0 t) : u * localRate K (k^2) (k^2) ≤ 2 := by
  rw [two_rate _ h.ksq.1,mul_add]
  have m := mul_le_mul_of_nonneg_right hu.2 (mul_pos h.K0 h.ksq.1).le
  have a : u * (1/(k^2)^2) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (pow_pos h.ksq.1 _),← pow_mul]; exact hu.2.trans h.visc
  linarith only [a,m,h.phase]

theorem narrow : Narrow k (k^2)⁻¹ := by
  have a := inv_mul_cancel₀ h.ksq.1.ne'
  exact ⟨h.k0,a.ge,by linarith⟩

theorem tK : t*K = (k^2)⁻¹ := by rw [← one_div,eq_div_iff h.ksq.1.ne',h.phase]

theorem tK_ge : 1 ≤ t*K := h.tK.ge.trans' (one_le_inv₀ h.ksq.1 |>.mpr h.ksq.2)

end Scale

theorem trial_size (hp : 0 ≤ P) : ∃ M ≥ 1, ∀ {S K t k : ℝ}, Scale S K t k →
    ∀ {y : ℝ → Tear}, Differential Wave.Even H10 P S K (data k) y →
    ∀ u ∈ Icc 0 t, k^2 * size S K (clock u) (k^2) (y (clock u)) ≤ M := by
  obtain ⟨D,d⟩ := controls
  obtain ⟨L,C,v⟩ := coercive 1
  let A := coeff D L*C*Real.exp (2*1)
  have cp := one_pos.trans_le v.2.1
  have lp := one_pos.trans_le v.1
  have g := coeff_pos d v.1
  have ap : 0 < A := by unfold A; positivity
  refine ⟨1+C*(1+156000+L)*Real.exp (A*2),le_add_of_nonneg_right (by positivity),?_⟩
  intro S K t k h y dy u hu
  have p := h.k0
  have z := h.ksq
  have l : k^2 ∈ Ioc 0 (k^2) := ⟨z.1,le_rfl⟩
  have a := fixed_growth v d hp h.S0 h.K0 (h.upper hu) z l
    (fun _ _ => Or.inl rfl) dy
  have m := v.2.2 S K (clock u) _ _ (h.clock_mem hu) z l (Or.inl rfl) (y (clock u))
  have b := fixed_input h.S0 h.K0 v.1 z z.1 (data k)
  rw [h.total_ini,h.sheet_eq] at b
  have i : k^2 * energy (fixed L (k^2) (k^2)) S K 0 (data k) ≤ 1+156000+L := by
    apply le_of_mul_le_mul_right _ p
    linarith only [b,mul_le_mul_of_nonneg_right h.k1 p.le]
  have e : A * u * localRate K (k^2) (k^2) ≤ A*2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.rate hu) ap.le
  have b1 := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (penalty_nn z.1 z.1 _)).trans
      (m.trans (mul_le_mul_of_nonneg_left a cp.le))) z.1.le
  have b2 := mul_le_mul_of_nonneg_left (mul_le_mul i (Real.exp_le_exp.mpr e)
    (Real.exp_pos _).le (by positivity)) cp.le
  unfold A at *
  linarith only [b1,b2]

end Stagnation.Early2
