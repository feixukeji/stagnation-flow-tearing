import Stagnation.Early2.Interval

/-! The Wronskian F a' − F' a is unchanged by removing the neutral
profile. This removes the large derivative from the forcing estimate. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Early2

def shape (s : ℝ) : H1 :=
  ⟨WithLp.toLp 2 (Grow.rescale (r s) (H1.toL2 profile),Grow.qcoord (r s) profile),by
    refine ⟨Grow.p profile,?_⟩
    change (Grow.rescale (r s) (H1.toL2 profile) : ℝ → ℂ) =ᵐ[μp]
      fun x => Grow.p profile + prim (Grow.qcoord (r s) profile) x
    filter_upwards [Grow.rescale_ae (r_pos s) (H1.toL2 profile),
      Measure.QuasiMeasurePreserving.ae (Grow.dilation_null (r_pos s)) (H1.ae_eq profile),
      ae_μp_pos] with x e f hx
    rw [e,f,Grow.dilated_value (r_pos s) profile hx.le,Grow.qcoord,Grow.prim_mulL2]⟩

theorem shape_f (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    H1.f (shape s) x = (G (r s*x):ℂ) := by
  apply H1.f_unique (g := fun x => (G (r s*x):ℂ))
    (Complex.continuous_ofReal.comp (G_cont.comp (continuous_const.mul continuous_id))).continuousOn
    _ x hx
  filter_upwards [Grow.rescale_ae (r_pos s) (H1.toL2 profile),
    Measure.QuasiMeasurePreserving.ae (Grow.dilation_null (r_pos s)) (H1.ae_eq profile),
    ae_μp_pos] with y a b h
  exact a.trans (b.trans (profile_f (mul_pos (r_pos s) h).le))

theorem shape_d (s : ℝ) : ∀ᵐ x ∂μp,
    H1.d (shape s) x = (r s:ℂ)*Complex.ofReal (deriv G (r s*x)) := by
  change ∀ᵐ x ∂μp, Grow.qcoord (r s) profile x = _
  unfold Grow.qcoord
  rw [← profile_d]
  filter_upwards [Lp.coeFn_smul (r s:ℂ) (Grow.rescale (r s) (H1.toL2 slopeProfile)),
    Grow.rescale_ae (r_pos s) (H1.toL2 slopeProfile),
    Measure.QuasiMeasurePreserving.ae (Grow.dilation_null (r_pos s)) (H1.ae_eq slopeProfile),
    ae_μp_pos] with x h i j hx
  rw [h,Pi.smul_apply,smul_eq_mul,i,j,slopeProfile_f (mul_pos (r_pos _) hx).le]

def wr (s : ℝ) (a : H1) := field s (H1.d a) - slope s (H1.toL2 a)
def rest (s : ℝ) (a : H1) := a - amplitude s a • shape s

theorem wr_shape (s : ℝ) : wr s (shape s) = 0 := by
  rw [wr,sub_eq_zero,← Comoving.B_slope]
  apply Lp.ext
  filter_upwards [ae_μp_pos,field_value s (H1.d (shape s)),shape_d s,H1.ae_eq (shape s),
    mulL_ae (B_C1 s).bm' (H1.toL2 (shape s))] with x hx f d a b
  rw [f,d,b,a,shape_f s hx.le,Bx_eq,F]
  push_cast; ring

theorem wr_rest (s : ℝ) (a : H1) : wr s a = wr s (rest s a) := by
  have e := sub_eq_zero.mp (wr_shape s)
  simp only [wr,rest,map_sub,map_smul,e]
  abel

theorem rest_trace (s : ℝ) (a : H1) : trace (rest s a) = trace a := by
  simp [trace,rest,H1.f_sub,H1.f_smul,shape_f _ le_rfl]

theorem back_rest (s : ℝ) (a : H1) : back s (rest s a) = Grow.err (back s a) := by
  apply H1.eq_of_f
  intro x hx
  obtain ⟨y,hy,h⟩ : ∃ y ≥ 0, x = r s*y :=
    ⟨x/r s,div_nonneg hx.le (r_pos _).le,(mul_div_cancel₀ _ (r_pos _).ne').symm⟩
  rw [h,back_f _ _ hy,Grow.err,H1.f_sub,H1.f_smul,profile_f (mul_nonneg (r_pos _).le hy),
    back_f _ _ hy,rest,H1.f_sub,H1.f_smul,shape_f _ hy,amplitude]

theorem rest_bound : ∃ D ≥ 1, ∀ s (a : H1),
    ‖H1.d (rest s a)‖^2 ≤ D*(remSq s a + ‖trace a‖^2) := by
  obtain ⟨D,hD,d⟩ := Grow.err_bound
  refine ⟨D,hD,fun s a => ?_⟩
  have k := d (back s a)
  rw [trace_back] at k
  rw [← back_dx s (rest s a),back_rest,remSq]
  linarith only [mul_le_mul_of_nonneg_left k (r_pos s).le,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg ‖trace a‖) (r_le s))
      (one_pos.trans_le hD).le]

theorem amplitude_bound : ∃ D ≥ 1, ∀ s (a : H1), s ∈ Icc 0 (clock 1) →
    ‖amplitude s a‖^2 ≤ D*(‖H1.d a‖^2+‖trace a‖^2) := by
  obtain ⟨D,hD,d⟩ := Grow.A_all
  have p := Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)
  refine ⟨D*Real.exp 1,one_le_mul_of_one_le_of_one_le hD p,fun s a hs => ?_⟩
  have h := d (back s a)
  rw [trace_back] at h
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (one_pos.trans_le hD).le
  rw [← back_dx s a]
  linarith only [mul_le_mul_of_nonneg_right (r_floor hs) (sq_nonneg ‖H1.d (back s a)‖),
    mul_le_mul_of_nonneg_right p (sq_nonneg ‖trace a‖)]

def fieldCap := β*√(J * Real.exp 1)

theorem fieldCap_pos : 0 < fieldCap := by
  have := β_pos; have := J_pos; unfold fieldCap; positivity

theorem field_E {s m : ℝ} (hs : s ∈ Icc 0 (clock 1)) (hm : 0 < m) :
    ‖field s (e m)‖ ≤ fieldCap := by
  have p := r_pos s
  have a : ‖H1.toL2 (shape s)‖ ≤ √(J*Real.exp 1) := by
    apply Real.le_sqrt_of_sq_le
    change ‖Grow.rescale (r s) (H1.toL2 profile)‖^2 ≤ _
    rw [Grow.rescale_sq p,profile_norm,div_le_iff₀ p,mul_assoc]
    exact le_mul_of_one_le_right J_pos.le (r_floor hs)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a β_pos.le)
  apply L2.norm_le_of_ae β_pos.le
  filter_upwards [ae_μp_pos,e_le hm,H1.ae_eq (shape s),field_value s (e m)]
    with x hx g i j
  rw [i,shape_f _ hx.le,j,F,Complex.ofReal_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg β_pos.le]
  exact mul_le_of_le_one_right (mul_nonneg β_pos.le (norm_nonneg _)) g

end Stagnation.Early2
