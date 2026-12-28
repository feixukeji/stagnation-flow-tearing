import Stagnation.Grow.Averaged

/-! Comparison over a time interval of bounded length in layer units.
No derivative of the frozen spectral projection is needed. -/
open Tearing Set Filter Topology MeasureTheory
noncomputable section
namespace Stagnation.Grow

variable {P k d H s r T : ℝ} {R : HH} {y f : ℝ → HH}

theorem integral_bound {g : ℝ → ℝ} (c : Continuous g) (ht : 0 ≤ T) {m : ℝ}
    (h : ∀ t ∈ Icc 0 T, g t ≤ m) : (∫ t in (0:ℝ)..T, g t) ≤ T*m := by
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using
    intervalIntegral.integral_mono_on (μ := volume) ht (c.intervalIntegrable _ _) intervalIntegrable_const h

theorem small_interval {u g : ℝ → ℝ} (cu : Continuous u) (cg : Continuous g)
    (ht : 0 ≤ T) (hr : 0 ≤ r) (h : r*T ≤ 1/2)
    (p : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (e : ∀ t ∈ Icc 0 T, u t - u 0 ≤ ∫ x in (0:ℝ)..t, g x)
    (b : ∀ t ∈ Icc 0 T, g t ≤ r*u t) :
    ∀ t ∈ Icc 0 T, u t ≤ 2*u 0 := by
  obtain ⟨t,a,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) cu.continuousOn
  have i := integral_bound cg a.1 (m := r*u t) fun x hx =>
    (b x (Icc_subset_Icc_right a.2 hx)).trans
      (mul_le_mul_of_nonneg_left (m (Icc_subset_Icc_right a.2 hx)) hr)
  have z := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left a.2 hr).trans h) (p t a)
  intro x hx
  exact (m hx).trans (by linarith only [z,i,e t a])

def factor (H : ℝ) := H+4*H^3
def tolerance (H : ℝ) := 1/(16*H^4)

theorem tol_bounds (h : 1 ≤ H) :
    0 < tolerance H ∧ tolerance H ≤ 1/2 ∧
    2*tolerance H*H^2 ≤ 1/4 ∧ 3*tolerance H*H^4 ≤ 1/4 := by
  have p := one_pos.trans_le h
  unfold tolerance
  refine ⟨by positivity,?_,?_,?_⟩ <;> field_simp <;>
    nlinarith [one_le_pow₀ (n := 4) h,one_le_pow₀ (n := 2) h]

theorem atten_anti (hs : 0 ≤ s) : Antitone (atten s) := by
  intro x y h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by nlinarith))

theorem compare_slab (b : Forced P k d y f) (hp : 0 ≤ P) (hk : 0 < k)
    (hn : Split k d H R) (g : Graph P k d R ((s:ℂ) • R)) (hs : 0 ≤ s)
    (hr : 0 < r) (ht : 0 ≤ T) (sm : factor H*r*T ≤ tolerance H)
    (err : ∀ t ∈ Icc 0 T, N k d (f t) ≤ r^2*N k d (y t)) :
    atten s T * N k d (y T) ≤ 2*H^2*N k d (y 0) ∧
    (N k d (y 0) ≤ H * amp k d R (y 0) → atten s T ≤ tolerance H →
      N k d (y 0) ≤ 4*H^2*(atten s T*(-E k (y T)))) := by
  have h := hn.one
  have p := hn.pos
  have tp := (tol_bounds h).1
  have fp : 0 < factor H := by unfold factor; positivity
  let w := fun t => atten s t * sum k d R (y t)
  let a := fun t => loss k d r R (y t) (f t)
  let z := fun t => atten s t * a t
  have ca : Continuous a := loss_cont k d r R b.continuous b.source
  have cz : Continuous z := (atten_cont s).mul ca
  have cw : Continuous w := (atten_cont s).mul (sum_cont k d R b.continuous)
  have e0 : w 0 = sum k d R (y 0) := by simp [w,atten]
  have w0 : 0 ≤ w 0 := by rw [e0]; exact hn.sum_nn _
  have m (t : ℝ) (a' : t ∈ Icc 0 T) : z t ≤ factor H*r*w t := by
    rw [show z t = atten s t*a t from rfl,show w t = atten s t*sum k d R (y t) from rfl,
      mul_left_comm (factor H*r)]
    exact mul_le_mul_of_nonneg_left (hn.loss_le hr (err _ a')) (atten_pos _ _).le
  have v := small_interval cw cz ht (mul_pos fp hr).le (sm.trans (tol_bounds h).2.1)
    (fun t _ => mul_nonneg (atten_pos _ _).le (hn.sum_nn _))
    (fun t he => by rw [e0]; exact b.total hp hk hn g hr hs he.1) m
  have i := v T ⟨ht,le_rfl⟩
  have q := hn.sum_le (y 0)
  rw [e0] at i
  change atten s T*sum k d R (y T) ≤ _ at i
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hn.N_le (y T)) (atten_pos s T).le,
      mul_le_mul_of_nonneg_left i p.le,mul_le_mul_of_nonneg_left q p.le]
  intro entry long
  have j (t : ℝ) (e : t ∈ Icc 0 T) : z t ≤ factor H*r*(2*w 0) :=
    (m t e).trans (mul_le_mul_of_nonneg_left (v t e) (mul_pos fp hr).le)
  have lo := (b.growing hk hn g hr ht).trans (integral_bound cz ht j)
  have up : atten s T*(perp k R (y T)-perp k R (y 0)) ≤ T*(factor H*r*(2*w 0)) := by
    have l := mul_le_mul_of_nonneg_left (b.stable hp hk hn g hr ht) (atten_pos s T).le
    rw [← intervalIntegral.integral_const_mul] at l
    refine l.trans (integral_bound (continuous_const.mul ca) ht fun t e => ?_)
    exact (mul_le_mul_of_nonneg_right (atten_anti hs e.2)
      (hn.loss_nn hr (y t) (f t))).trans (j t e)
  let B := N k d (y 0)
  have bp : 0 ≤ B := N_nn _ hn.dp _
  have wB : w 0 ≤ H*B := e0.le.trans q
  have cost : T*(factor H*r*(2*w 0)) ≤ 2*tolerance H*H*B := by
    linarith only [mul_le_mul_of_nonneg_right sm w0,mul_le_mul_of_nonneg_left wB tp.le]
  have top : atten s T * perp k R (y T) ≤ 3*tolerance H*H*B := by
    have n : perp k R (y 0) ≤ H*B := (le_add_of_nonneg_left
      (amp_nn hn.dp k R (y 0))).trans q
    linarith only [up,cost,mul_le_mul long n (hn.perp_nn _) tp.le]
  have bot : B ≤ 2*H*(atten s T*amp k d R (y T)) := by
    have e := (tol_bounds h).2.2.1
    change B ≤ _ at entry
    linarith only [entry,mul_le_mul_of_nonneg_left (lo.trans cost) p.le,
      mul_le_mul_of_nonneg_right e bp,bp]
  have l := hn.E_le (y T)
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ p] at l
  change B ≤ _
  have := atten_pos s T
  linarith only [bot,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ H*atten s T),
    mul_le_mul_of_nonneg_left top (by positivity : 0 ≤ H^3),
    mul_le_mul_of_nonneg_right (tol_bounds h).2.2.2 bp,bp]

end Stagnation.Grow
