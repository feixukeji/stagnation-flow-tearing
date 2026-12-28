import Stagnation.Positive

/-! Physical length units and the longitudinal Fourier convention.
At time t take (r,y) = (δ x, 2π e^t Y). Mathlib uses exp(-2π i kY),
so the transformed absolute frequency k is precisely K₀. -/
open Set MeasureTheory Filter Topology Tearing
open scoped ENNReal
noncomputable section
namespace Stagnation.Slices

def scale (a b : ℝ) : Plane → Plane := Prod.map (a * ·) (b * ·)

variable {a b : ℝ}
theorem scale_map (ha : 0 < a) (hb : 0 < b) :
    Measure.map (scale a b) volume = ENNReal.ofReal (a*b)⁻¹ • volume := by
  have h : ∀ c : ℝ, 0 < c → Measure.map (c * ·) (volume : Measure ℝ) =
      ENNReal.ofReal c⁻¹ • volume := by
    intro c hc
    ext s hs
    rw [Measure.map_apply (show Measurable (c * ·) by fun_prop) hs,
      Measure.smul_apply,Real.volume_preimage_mul_left hc.ne',abs_of_pos (inv_pos.mpr hc)]; rfl
  rw [scale,Measure.volume_eq_prod,← Measure.map_prod_map volume volume
    (show Measurable (a * ·) by fun_prop) (show Measurable (b * ·) by fun_prop),h _ ha,h _ hb,
    Measure.prod_smul_right,Measure.prod_smul_left,smul_smul,mul_inv,
    ENNReal.ofReal_mul (by positivity),mul_comm]

theorem scale_meas (a b : ℝ) : Measurable (scale a b) := by
  unfold scale; fun_prop

theorem scale_null (ha : 0 < a) (hb : 0 < b) :
    Measure.QuasiMeasurePreserving (scale a b) volume volume := by
  refine ⟨(scale_meas _ _).aemeasurable,?_⟩
  rw [scale_map ha hb]
  intro s h
  rw [Measure.smul_apply,h,smul_zero]

theorem scale_mem (ha : 0 < a) (hb : 0 < b) (f : Field) :
    MemLp (f ∘ scale a b) 2 volume := by
  apply MemLp.comp_of_map _ (scale_meas a b).aemeasurable
  rw [scale_map ha hb]
  exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top

def scaleF (ha : 0 < a) (hb : 0 < b) (f : Field) : Field :=
  (scale_mem ha hb f).toLp _

theorem scaleF_ae (ha : 0 < a) (hb : 0 < b) (f : Field) :
    ∀ᵐ x ∂(volume : Measure Plane), scaleF ha hb f x = f (scale a b x) :=
  (scale_mem ha hb f).coeFn_toLp

theorem scale_sq (ha : 0 < a) (hb : 0 < b) (f : Field) :
    ‖scaleF ha hb f‖^2 = (a*b)⁻¹*‖f‖^2 := by
  rw [norm_sq,norm_sq]
  have k : AEStronglyMeasurable (fun x => ‖f x‖^2)
      (Measure.map (scale a b) volume) :=
    ((Lp.stronglyMeasurable f).norm.pow 2).aestronglyMeasurable
  have e := integral_map (scale_meas a b).aemeasurable k
  rw [scale_map ha hb,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at e
  rw [e]
  apply integral_congr_ae
  filter_upwards [scaleF_ae ha hb f] with x h using by rw [h]

theorem scale_inv (ha : 0 < a) (hb : 0 < b) (f : Field) :
    scaleF ha hb (scaleF (inv_pos.mpr ha) (inv_pos.mpr hb) f) = f := by
  apply Lp.ext
  filter_upwards [scaleF_ae ha hb (scaleF (inv_pos.mpr ha) (inv_pos.mpr hb) f),
    Measure.QuasiMeasurePreserving.ae (scale_null ha hb) (scaleF_ae (inv_pos.mpr ha) (inv_pos.mpr hb) f)] with x e k
  rw [e,k]
  cases x; simp [scale,ha.ne',hb.ne']

def scaleL (ha : 0 < a) (hb : 0 < b) : Field →L[ℝ] Field :=
  LinearMap.mkContinuous
    { toFun := scaleF ha hb
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [scaleF_ae ha hb (f+g), scaleF_ae ha hb f,scaleF_ae ha hb g,
          Measure.QuasiMeasurePreserving.ae (scale_null ha hb) (Lp.coeFn_add f g),
          Lp.coeFn_add (scaleF ha hb f) (scaleF ha hb g)] with x s u v c d
        rw [s,c,Pi.add_apply,d,Pi.add_apply,u,v]
      map_smul' := fun r f => by
        change scaleF ha hb (r • f) = r • scaleF ha hb f
        apply Lp.ext
        filter_upwards [scaleF_ae ha hb (r • f),scaleF_ae ha hb f,
          Measure.QuasiMeasurePreserving.ae (scale_null ha hb) (Lp.coeFn_smul r f),Lp.coeFn_smul r (scaleF ha hb f)]
          with x s u c d
        rw [s,c,Pi.smul_apply,d,Pi.smul_apply,u] }
    (√((a*b)⁻¹)) fun x => by
      change ‖scaleF ha hb x‖ ≤ _
      apply le_of_sq_le_sq _ (by positivity)
      rw [scale_sq,mul_pow,Real.sq_sqrt (by positivity)]

theorem scale_bij (ha : 0 < a) (hb : 0 < b) : Function.Bijective (scaleL ha hb) := by
  constructor
  · intro x y h
    have e : scaleF ha hb (x-y) = 0 := by
      change scaleL ha hb _ = _
      rw [map_sub,h,sub_self]
    have k := scale_sq ha hb (x-y)
    rw [e,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at k
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      ((mul_eq_zero.mp k.symm).resolve_left (by positivity))))
  exact fun f => ⟨_,scale_inv ha hb f⟩

def scaleEquiv (ha : 0 < a) (hb : 0 < b) : Field ≃L[ℝ] Field :=
  ContinuousLinearEquiv.ofBijective (scaleL ha hb) (LinearMap.ker_eq_bot.mpr (scale_bij ha hb).1)
    (LinearMap.range_eq_top.mpr (scale_bij ha hb).2)

def length (t : ℝ) := 2*Real.pi*Real.exp t
theorem length_pos (t : ℝ) : 0 < length t := by unfold length; positivity

def longitudinal {S : ℝ} (hs : 0 < S) (t : ℝ) : Field ≃L[ℝ] Positive :=
  (scaleEquiv (inv_pos.mpr (Real.sqrt_pos.mpr hs)) (length_pos t)).trans positiveEquiv

theorem longitudinal_norm {S : ℝ} (hs : 0 < S) (t : ℝ) (u : Field) :
    ‖u‖^2 = 2 * (δ S * length t) * ‖longitudinal hs t u‖^2 := by
  have a : 0 < δ S := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  change _ = 2 * (δ S * length t) * ‖positiveFT (scaleF a (length_pos t) u)‖^2
  rw [mul_comm (2:ℝ),mul_assoc,positive_norm,scale_sq,mul_inv_cancel_left₀
    (mul_pos a (length_pos t)).ne']

end Stagnation.Slices
