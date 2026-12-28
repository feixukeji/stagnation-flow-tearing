import Stagnation.Grow.Weak

/-! Half-line dilation and the exact derivative coordinates for the limit. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Stagnation.Grow
variable {d k P : ℝ}

theorem dilation_map (hd : 0 < d) :
    Measure.map (d * ·) μp = ENNReal.ofReal d⁻¹ • μp := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,Measure.smul_apply,
    μp,Measure.restrict_apply ((show Measurable (d * ·) by fun_prop) hs),
    Measure.restrict_apply hs]
  have e : (d * ·) ⁻¹' (s ∩ Ioi 0) = (d * ·) ⁻¹' s ∩ Ioi 0 := by
    ext x; simp [mul_pos_iff_of_pos_left hd]
  rw [← e,Real.volume_preimage_mul_left hd.ne',abs_of_pos (by positivity)]; rfl

theorem dilation_null (hd : 0 < d) : Measure.QuasiMeasurePreserving (d * ·) μp μp := by
  refine ⟨(show Measurable (d * ·) by fun_prop).aemeasurable,?_⟩
  rw [dilation_map hd]; intro s hs; rw [Measure.smul_apply,hs,smul_zero]

theorem scale_mem (hd : 0 < d) (u : L2) : MemLp (fun x => u (d*x)) 2 μp := by
  refine MemLp.comp_of_map (g := (u : ℝ → ℂ)) ?_
    (show Measurable (d * ·) by fun_prop).aemeasurable
  rw [dilation_map hd]
  exact (L2.memLp u).smul_measure ENNReal.ofReal_ne_top

def rescale (d : ℝ) (u : L2) : L2 :=
  if h : 0 < d then (scale_mem h u).toLp _ else 0

theorem rescale_ae (hd : 0 < d) (u : L2) :
    ∀ᵐ x ∂μp, rescale d u x = u (d*x) := by
  rw [rescale,dif_pos hd]; exact (scale_mem hd u).coeFn_toLp

theorem rescale_sq (hd : 0 < d) (u : L2) : ‖rescale d u‖^2 = ‖u‖^2 / d := by
  have e := integral_map (μ := μp) (show Measurable (d * ·) by fun_prop).aemeasurable
    (f := fun x => ‖u x‖^2) (((Lp.stronglyMeasurable u).norm.pow 2).aestronglyMeasurable)
  rw [dilation_map hd,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at e
  rw [L2.norm_sq,L2.norm_sq,div_eq_inv_mul, e]
  exact integral_congr_ae ((rescale_ae hd u).mono fun x hx => by dsimp; rw [hx])

theorem rescale_prim (hd : 0 < d) (u : L2) {x : ℝ} (hx : 0 ≤ x) :
    (d:ℂ)*prim (rescale d u) x = prim u (d*x) := by
  have e := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := x) u d
  rw [mul_zero,Complex.real_smul] at e
  rw [prim_congr (rescale_ae hd u),prim_of_nonneg _ hx,e,prim_of_nonneg _ (mul_nonneg hd.le hx)]

theorem dilated_value (hd : 0 < d) (u : H1) {x : ℝ} (hx : 0 ≤ x) :
    H1.f u (d*x) = p u + d * prim (rescale d (H1.d u)) x := by
  rw [rescale_prim hd _ hx,prim_of_nonneg _ (by positivity),p_apply,H1.f_eq_int u (by positivity)]

theorem prim_mulL2 (a : ℂ) (u : L2) (x : ℝ) :
    prim (a • u : L2) x = a*prim u x := by
  rw [prim_congr (Lp.coeFn_smul a u)]
  exact prim_smul a u x

theorem norm_mulL2 (a : ℝ) (u : L2) : ‖(a:ℂ) • u‖^2 = a^2*‖u‖^2 := by
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def qcoord (d : ℝ) (v : H1) := (d:ℂ) • rescale d (H1.d v)
def rcoord (d : ℝ) (v' : H1) := ((d^2:ℝ):ℂ) • rescale d (H1.d v')
def wcoord (d : ℝ) (w : L2) := ((1/d:ℝ):ℂ) • rescale d w

theorem qcoord_sq (hd : 0 < d) (v : H1) :
    ‖qcoord d v‖^2 = d * ‖H1.d v‖^2 := by
  rw [qcoord,norm_mulL2,rescale_sq hd]; field_simp

theorem rcoord_sq (hd : 0 < d) (v : H1) :
    ‖rcoord d v‖^2 = d^3 * ‖H1.d v‖^2 := by
  rw [rcoord,norm_mulL2,rescale_sq hd]; field_simp

theorem wcoord_sq (hd : 0 < d) (w : L2) :
    ‖wcoord d w‖^2 = (1/d^2*‖w‖^2)/d := by
  rw [wcoord,norm_mulL2,rescale_sq hd]; field_simp

theorem velocity_value (hd : 0 < d) {v : H1} (hv : v ∈ H10) {x : ℝ} (hx : 0 ≤ x) :
    H1.f v (d*x) = prim (qcoord d v) x := by
  rw [dilated_value hd v hx,qcoord,prim_mulL2,p_apply,mem_H10.mp hv,zero_add]

theorem second_value (hd : 0 < d) {v v' : H1} (h : H1.toL2 v' = H1.d v) :
    ∀ᵐ x ∂μp, qcoord d v x = (d:ℂ)*p v' + prim (rcoord d v') x := by
  rw [qcoord,← h,rcoord]
  filter_upwards [Lp.coeFn_smul (d:ℂ) (rescale d (H1.toL2 v')),
    rescale_ae hd (H1.toL2 v'),Measure.QuasiMeasurePreserving.ae (dilation_null hd)
      (H1.ae_eq v'),ae_μp_pos] with x a b c hx
  rw [a,Pi.smul_apply,smul_eq_mul,b,c,dilated_value hd v' hx.le,prim_mulL2]
  push_cast; ring

theorem mismatch_value (hd : 0 < d) (U : HH) (h : A (HH.p1 U) = 1) :
    ∀ᵐ x ∂μp, wcoord d (mismatch U) x =
      p (HH.p1 U)/d + prim (rescale d (H1.d (err (HH.p1 U)))) x +
      (G (d*x) / d : ℝ)*(1 - prim (qcoord d (HH.x U)) x) := by
  let a := HH.p1 U
  let v := HH.x U
  have m : ∀ᵐ x ∂μp, mismatch U x = H1.f a x - G x * H1.f v x := by
    rw [mismatch_eq]
    filter_upwards [Lp.coeFn_sub (H1.toL2 a) (mulL G (H1.toL2 v)),H1.ae_eq a,
      mulL_ae Comoving.bddG (H1.toL2 v),H1.ae_eq v] with x e u t l
    change (H1.toL2 a - mulL G (H1.toL2 v)) x = _
    rw [e,Pi.sub_apply,u,t,l]
  rw [wcoord]
  filter_upwards [Lp.coeFn_smul ((1/d:ℝ):ℂ) (rescale d (mismatch U)),
    rescale_ae hd (mismatch U),Measure.QuasiMeasurePreserving.ae (dilation_null hd) m,
    ae_μp_pos] with x e b c hx
  have g : p (err a) = p a := by simp [err]
  have w : H1.f a (d*x) - G (d*x) =
      p a + d*prim (rescale d (H1.d (err a))) x := by
    rw [← g,← dilated_value hd _ hx.le]
    unfold err a; rw [H1.f_sub,H1.f_smul,h,one_mul,profile_f (by positivity)]
  rw [e,Pi.smul_apply,smul_eq_mul,b,c,velocity_value hd (HH.x_mem U) hx.le]
  rw [sub_eq_iff_eq_add.mp w]
  unfold a; push_cast; field_simp; ring

theorem visc_lap_bound (k : ℝ) (U : HV) :
    ‖H1.d (HV.x1 U)‖^2 ≤ ‖HV.Lx k U‖^2 := by
  have m := H1.ibp_inner (HV.x1 U) (HH.x (HV.j U))
  rw [HV.x1_eq,mem_H10.mp (HH.x_mem _),map_zero,zero_mul,neg_zero] at m
  have e := congrArg Complex.re m
  rw [Complex.add_re,Comoving.re_self,Complex.zero_re] at e
  rw [HV.Lx_apply,norm_sub_sq (𝕜 := ℂ),inner_smul_left,map_pow,Complex.conj_ofReal,
    ← Complex.ofReal_pow,show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl,Complex.re_ofReal_mul]
  linarith only [congrArg (fun t => k^2*t) e,
    sq_nonneg ‖((k^2:ℝ):ℂ) • H1.toL2 (HH.x (HV.j U))‖,sq_nonneg (k*‖H1.d (HH.x (HV.j U))‖)]

end Stagnation.Grow
