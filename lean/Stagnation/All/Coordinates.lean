import Stagnation.All.Odd
import Stagnation.Grow.Rescale

/-! Express the outer coordinates of a transported flux in the original
sheet variable. We use the null coordinates from Grow.Remainder. -/
open Set Filter Topology Tearing MeasureTheory
open Stagnation.Comoving
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace Stagnation.All

def back (s : ℝ) (a : H1) : H1 :=
  ⟨WithLp.toLp 2 (Grow.rescale (r s)⁻¹ (H1.toL2 a),Grow.qcoord (r s)⁻¹ a),by
    have h := inv_pos.mpr (r_pos s)
    refine ⟨Grow.p a,?_⟩
    change (Grow.rescale (r s)⁻¹ (H1.toL2 a) : ℝ → ℂ) =ᵐ[μp]
      fun x => Grow.p a + prim (Grow.qcoord (r s)⁻¹ a) x
    filter_upwards [Grow.rescale_ae h (H1.toL2 a),
      Measure.QuasiMeasurePreserving.ae (Grow.dilation_null h) (H1.ae_eq a),ae_μp_pos]
      with x e f hx
    rw [e,f,Grow.dilated_value h a hx.le,Grow.qcoord,Grow.prim_mulL2]⟩

theorem back_val (s : ℝ) (a : H1) : H1.toL2 (back s a) = Grow.rescale (r s)⁻¹ (H1.toL2 a) := rfl

theorem back_dx (s : ℝ) (a : H1) : r s * ‖H1.d (back s a)‖^2 = ‖H1.d a‖^2 := by
  change r s * ‖Grow.qcoord (r s)⁻¹ a‖^2 = _
  rw [Grow.qcoord_sq (inv_pos.mpr (r_pos s)),mul_inv_cancel_left₀ (r_pos s).ne']

theorem back_f (s : ℝ) (a : H1) {x : ℝ} (hx : 0 ≤ x) :
    H1.f (back s a) (r s*x) = H1.f a x := by
  have h := inv_pos.mpr (r_pos s)
  have e : (H1.toL2 (back s a) : ℝ → ℂ) =ᵐ[μp] fun y => H1.f a ((r s)⁻¹*y) := by
    rw [back_val]
    filter_upwards [Grow.rescale_ae h (H1.toL2 a),
      Measure.QuasiMeasurePreserving.ae (Grow.dilation_null h) (H1.ae_eq a)] with y i j
    exact i.trans j
  rw [H1.f_unique ((H1.f_continuous a).comp
    (continuous_const.mul continuous_id)).continuousOn e _ (mul_nonneg (r_pos _).le hx)]
  simp [(r_pos s).ne']

theorem back_V (s : ℝ) (a : H1) :
    r s * Vq (back s a) = (⟪H1.toL2 a,pot s (H1.toL2 a)⟫_ℂ).re := by
  have h := r_pos s
  let f := fun y => V y * ‖H1.f (back s a) y‖^2
  have c : Continuous f := V_cont.mul ((H1.f_continuous _).norm.pow 2)
  have e := integral_map (μ := μp) (show Measurable (r s * ·) by fun_prop).aemeasurable
    (f := f) c.aestronglyMeasurable
  rw [Grow.dilation_map h,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at e
  have z := integrates_mul _ (H1.ae_eq a) (pot s) (q s) (pot_ae s _)
  rw [← z.2]
  calc
    _ = r s^2 * (∫ x, f (r s*x) ∂μp) := by
      rw [← e]
      change r s * Vq (back s a) = r s^2*((r s)⁻¹*Vq (back s a))
      field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_μp_pos] with x hx
      rw [show f (r s*x) = V (r s*x)*‖H1.f a x‖^2 by unfold f; rw [back_f s a hx.le],q,mul_assoc]

def amplitude (s : ℝ) (a : H1) := Grow.A (back s a)
def trace (a : H1) := H1.f a 0
def remSq (s : ℝ) (a : H1) := r s * Grow.rest (back s a)
def bulk (S K s : ℝ) (x : Tear) :=
  remSq s x.1 + c S K s * ‖val Wave.Even x.1‖^2 + en (c S K s) x.2
def size (S K s b : ℝ) (x : Tear) :=
  bulk S K s x + ‖trace x.1‖^2 / b + b * ‖amplitude s x.1‖^2

theorem remSq_nn (s : ℝ) (a : H1) : 0 ≤ remSq s a :=
  mul_nonneg (r_pos _).le (Grow.rest_nn _)

theorem bulk_ge (S K s : ℝ) (x : Tear) :
    remSq s x.1 ≤ bulk S K s x :=
  (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (le_add_of_nonneg_right (en_nonneg (sq_nonneg _) _))

theorem bulk_nn (S K s : ℝ) (x : Tear) : 0 ≤ bulk S K s x :=
  (remSq_nn _ _).trans (bulk_ge S K s x)

theorem bulk_g (S K s : ℝ) (x : Tear) : en (c S K s) x.2 ≤ bulk S K s x :=
  le_add_of_nonneg_left (add_nonneg (remSq_nn _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem size_nn (S K s : ℝ) {b : ℝ} (hb : 0 < b) (x : Tear) : 0 ≤ size S K s b x :=
  add_nonneg (add_nonneg (bulk_nn _ _ _ _) (by positivity)) (by positivity)

theorem trace_back (s : ℝ) (a : H1) : Grow.p (back s a) = trace a := by
  simpa only [mul_zero,Grow.p_apply,trace] using back_f s a (le_refl 0)

theorem diagonal (S K s : ℝ) (x : Tear) :
    energy potential S K s x = bulk S K s x -
      2*r s*(conj (trace x.1) * amplitude s x.1).re := by
  have e := Grow.q_diagonal 0 (back s x.1)
  rw [trace_back,Qr,nk2] at e
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero] at e
  have f := congrArg (r s * ·) e
  rw [mul_sub,back_dx,back_V] at f
  rw [energy_eq,total,en,bulk,remSq,amplitude]
  change ‖H1.d x.1‖^2 + c S K s * ‖val Wave.Even x.1‖^2 + _ -
    (⟪H1.toL2 x.1,pot s (H1.toL2 x.1)⟫_ℂ).re = _
  linarith only [f]

theorem coordinates :
    ∃ D ≥ 1, ∀ s : ℝ, ∀ a : H1,
      ‖H1.d a‖^2 ≤ D*(remSq s a + ‖trace a‖^2 + ‖amplitude s a‖^2) ∧
      ∀ x ≥ 0, ‖H1.f a x - (amplitude s a * G (r s*x) + trace a)‖^2 ≤
        x*D*(remSq s a + ‖trace a‖^2) := by
  obtain ⟨B,hB,k⟩ := Grow.derivative_bound
  obtain ⟨C,hC,l⟩ := Grow.err_bound
  let D := max B C
  have hd : 1 ≤ D := hB.trans (le_max_left _ _)
  refine ⟨D,hd,fun s a => ?_⟩
  let v := back s a
  have n := Grow.rest_nn v
  have p := r_pos s
  have dp := one_pos.trans_le hd
  have i : r s*‖Grow.p v‖^2 ≤ ‖trace a‖^2 := by
    rw [show Grow.p v = trace a from trace_back _ _]
    exact mul_le_of_le_one_left (sq_nonneg _) (r_le _)
  constructor
  · rw [← back_dx s a]
    have g := (k v).trans (mul_le_mul_of_nonneg_right (show B ≤ D from le_max_left _ _)
      (by positivity))
    have j := mul_le_of_le_one_left (sq_nonneg ‖Grow.A v‖) (r_le s)
    change r s * ‖H1.d v‖^2 ≤ D * (r s * Grow.rest v + ‖trace a‖^2 + ‖Grow.A v‖^2)
    linarith only [mul_le_mul_of_nonneg_left g p.le,mul_le_mul_of_nonneg_left i dp.le,
      mul_le_mul_of_nonneg_left j dp.le]
  intro x hx
  have g := (l v).trans (mul_le_mul_of_nonneg_right (show C ≤ D from le_max_right _ _)
    (by positivity))
  have t := pow_le_pow_left₀ (norm_nonneg _)
    (H1.f_sub_zero_le (Grow.err v) (mul_nonneg p.le hx)) 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg p.le hx)] at t
  have e : H1.f (Grow.err v) (r s*x) - H1.f (Grow.err v) 0 =
      H1.f a x - (amplitude s a * G (r s*x) + trace a) := by
    simp only [Grow.err,H1.f_sub,H1.f_smul,profile_f (mul_nonneg p.le hx),profile_trace,
      v,back_f s a hx,← Grow.p_apply,trace_back,amplitude,map_sub,map_smul,Grow.p_G]
    ring
  rw [e] at t
  refine t.trans ((mul_le_mul_of_nonneg_left g (mul_nonneg p.le hx)).trans ?_)
  change _ ≤ x*D*(r s * Grow.rest v + ‖trace a‖^2)
  linarith only [mul_le_mul_of_nonneg_left i (show 0 ≤ x*D by positivity)]

end Stagnation.All
