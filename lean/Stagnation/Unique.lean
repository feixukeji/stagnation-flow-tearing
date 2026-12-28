import Stagnation.Envelope
import Tearing.Max

/-! Inviscid uniqueness from strict quasiconcavity. In the variable
y = λ^(3/2), log(f^(7/2)) differs from log y + Tearing.ell y by
a constant. This avoids a second derivative of the gamma function. -/
open Set Filter Topology Tearing
noncomputable section
namespace Stagnation

def y0 (q : ℝ) := root 0 (mu q) ^ (3/2:ℝ)

theorem y0_mem {q : ℝ} (hq : 0 < q) : y0 q ∈ Ioo (0:ℝ) 1 := by
  have h := mu_pos hq
  obtain ⟨a,b,e⟩ := root_spec le_rfl h.le
  have ht := root_anti (P := 0) le_rfl (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
  rw [root_origin] at ht
  exact ⟨Real.rpow_pos_of_pos a _,Real.rpow_lt_one a.le ht (by norm_num)⟩

theorem y0_anti : StrictAntiOn y0 (Ioi 0) := by
  intro x hx y hy h
  have h1 := (mu_pos hx).le
  have h2 := (mu_pos hy).le
  exact Real.rpow_lt_rpow (root_spec le_rfl h2).1.le
    (root_anti le_rfl (mem_Ici.mpr h1) (mem_Ici.mpr h2) (mu_strict hx hy h)) (by norm_num)

theorem rate_power {q : ℝ} (hq : 0 < q) :
    rate 0 q ^ (7/2:ℝ) = (β^2/J * (4/Real.pi)) * (y0 q * Wm (y0 q)) := by
  have hb := β_pos; have hj := J_pos
  obtain ⟨hl,-,h⟩ := root_spec (P := 0) le_rfl (mu_pos hq).le
  rw [H_zero hl] at h
  have hp : (β*q)^((2/3:ℝ)*(7/2)) = β^2 / J * mu q := by
    rw [show (2/3:ℝ)*(7/2) = 7/3 by norm_num, Real.mul_rpow hb.le hq.le, mu,
      show (7/3:ℝ) = 2+1/3 by norm_num, Real.rpow_add hb, Real.rpow_two]
    field_simp
  rw [rate, Real.mul_rpow (by positivity) hl.le, ← Real.rpow_mul (by positivity), hp]
  conv_lhs => lhs; rw [← h]
  have r : root 0 (mu q)^(7/2:ℝ) = y0 q * root 0 (mu q)^2 := by
    rw [y0, ← Real.rpow_two, ← Real.rpow_add hl]; norm_num
  rw [r]
  have g : root 0 (mu q)^2 * Hd (root 0 (mu q)) = 4 / Real.pi * Wm (y0 q) := Hd_sq hl
  linear_combination (β^2/J*y0 q) * g

theorem rate_order {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (h : rate 0 q ≤ rate 0 r) :
    Real.log (y0 q) + ell (y0 q) ≤ Real.log (y0 r) + ell (y0 r) := by
  have e := Real.rpow_le_rpow (rate_pos le_rfl hq).le h (show (0:ℝ) ≤ 7/2 by norm_num)
  rw [rate_power hq, rate_power hr] at e
  have a := y0_mem hq; have b := y0_mem hr
  have c : 0 < β^2/J * (4/Real.pi) := by have := β_pos; have := J_pos; positivity
  have t := Real.log_le_log (mul_pos a.1 (Wm_pos a)) ((mul_le_mul_iff_right₀ c).mp e)
  rw [Real.log_mul a.1.ne' (Wm_pos a).ne',Real.log_mul b.1.ne' (Wm_pos b).ne',
    Wm_log a,Wm_log b] at t
  exact t

theorem rate_middle {x y z : ℝ} (hx : 0 < x) (h : x < y) (k : y < z)
    (hyx : rate 0 y ≤ rate 0 x) (hyz : rate 0 y ≤ rate 0 z) : False := by
  have hy := hx.trans h
  have hz := hy.trans k
  have a : y0 z < y0 y := y0_anti (mem_Ioi.mpr hy) (mem_Ioi.mpr hz) k
  have b : y0 y < y0 x := y0_anti (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) h
  obtain ⟨s,t,hs,ht,hst,eq⟩ := (show y0 y ∈ openSegment ℝ (y0 z) (y0 x) by
    rw [openSegment_eq_Ioo (a.trans b)]; exact ⟨a,b⟩)
  have l := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr (y0_mem hz).1)
    (mem_Ioi.mpr (y0_mem hx).1) (a.trans b).ne hs ht hst
  have m' := ell_strict.2 (y0_mem hz) (y0_mem hx) (a.trans b).ne hs ht hst
  rw [eq] at l m'
  simp only [smul_eq_mul] at l m'
  have h1 := mul_le_mul_of_nonneg_left (rate_order hy hz hyz) hs.le
  have h2 := mul_le_mul_of_nonneg_left (rate_order hy hx hyx) ht.le
  linarith [congrArg (fun c => c*(Real.log (y0 y)+ell (y0 y))) hst]

theorem m_unique : ∃! q : ℝ, 0 < q ∧ rate 0 q = m 0 := by
  obtain ⟨q,hq,h⟩ := (m_max (P := 0) le_rfl).1
  change rate 0 q = m 0 at h
  refine ⟨q,⟨hq,h⟩,fun r hr => ?_⟩
  have ne : ∀ x z, 0 < x → x < z → rate 0 x = m 0 → rate 0 z = m 0 → False := by
    intro x z hx h e f
    obtain ⟨y,a,b⟩ := exists_between h
    have g := rate_le (P := 0) le_rfl (hx.trans a)
    exact rate_middle hx a b (g.trans e.ge) (g.trans f.ge)
  exact le_antisymm (le_of_not_gt fun e => ne q r hq e h hr.2)
    (le_of_not_gt fun e => ne r q hr.1 e hr.2 h)

theorem I_stationary {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (he : I 0 q t = B 0 t) :
    logRate 0 (Real.log q) = logRate 0 (Real.log q - t) := by
  have m' : IsLocalMax (fun x => I 0 (Real.exp x) t) (Real.log q) := by
    apply Eventually.of_forall
    intro x
    change I 0 (Real.exp x) t ≤ I 0 (Real.exp (Real.log q)) t
    rw [Real.exp_log hq,he]
    exact I_le_B le_rfl (Real.exp_pos _) ht.le
  exact sub_eq_zero.mp (m'.hasDerivAt_eq_zero (I_log_deriv le_rfl _ _))

theorem no_two_windows {x y t : ℝ} (ht : 0 < t) (h : x < y)
    (e : logRate 0 x = logRate 0 (x-t)) (f : logRate 0 y = logRate 0 (y-t)) : False := by
  rcases le_total (logRate 0 x) (logRate 0 y) with k|k
  · exact rate_middle (Real.exp_pos (x-t)) (Real.exp_lt_exp.mpr (by linarith : x-t < x))
      (Real.exp_lt_exp.mpr h) e.le k
  exact rate_middle (Real.exp_pos (x-t)) (Real.exp_lt_exp.mpr (by linarith : x-t < y-t))
    (Real.exp_lt_exp.mpr (by linarith : y-t < y)) (f.ge.trans (k.trans e.le)) f.ge

theorem I_unique {t : ℝ} (ht : 0 < t) : ∃! q : ℝ, 0 < q ∧ I 0 q t = B 0 t := by
  obtain ⟨q,hq,h⟩ := (B_max (P := 0) le_rfl ht.le).1
  refine ⟨q,⟨hq,h⟩,fun r hr => ?_⟩
  have a := I_stationary ht hq h
  have b := I_stationary ht hr.1 hr.2
  rcases lt_trichotomy r q with k|k|k
  · exact (no_two_windows ht (Real.log_lt_log hr.1 k) b a).elim
  · exact k
  exact (no_two_windows ht (Real.log_lt_log hq k) a b).elim

end Stagnation
