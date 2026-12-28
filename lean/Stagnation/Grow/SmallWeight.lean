import Stagnation.Grow.Weight

/-! The derivative of the weight and the mass of the flux correction
are lower order. Only the finite derivative energy of Φ-X is used. -/
open Set Filter Topology Tearing MeasureTheory
noncomputable section
namespace Stagnation.Grow

theorem prim_tail (g : L2) {R x : ℝ} (hr : 0 < R) (hx : R ≤ x) :
    ‖prim g x‖ ≤ ‖prim g R‖ + √x*tail g R := by
  let f := (Ioi R).indicator (g : ℝ → ℂ)
  have m : MemLp f 2 μp := (L2.memLp g).indicator measurableSet_Ioi.nullMeasurableSet
  have e : prim g x - prim g R = ∫ t in R..x, f t := by
    rw [prim_sub_prim (L2.memLp _) hr.le (hr.le.trans hx)]
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hx] at ht
    exact (indicator_of_mem ht.1 _).symm
  have k : (∫ y in Ioi (0:ℝ), ‖f y‖^2) =
      ∫ y in Ioi (0:ℝ), (Ioi R).indicator (fun y => ‖g y‖^2) y := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by by_cases h : y ∈ Ioi R <;> simp [h,f]
  have b := norm_integral_le_sqrt m hr.le hx
  rw [← e,k] at b
  refine (norm_le_norm_sub_add _ (prim g R)).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (b.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (sub_le_self _ hr.le)) (Real.sqrt_nonneg _)))

theorem raw_small (z : ℂ) (g : L2) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun d => √d * ‖raw d z g x‖) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun y hy => Eventually.of_forall fun _ =>
    hy.trans_le (by positivity),fun ε he => ?_⟩
  obtain ⟨R,hr,h⟩ := ((eventually_gt_atTop 0).and
    ((tail_zero g).eventually (gt_mem_nhds (show 0 < ε/2/√x by positivity)))).exists
  have b := (lt_div_iff₀ (by positivity)).mp h
  have t : Tendsto (fun d => √d*(‖z‖+‖prim g R‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_mul,id_eq] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).sqrt.mul_const
        (‖z‖+‖prim g R‖))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hx hr),t.eventually (gt_mem_nhds (half_pos he))]
    with d hd u
  have dp := hd.1
  have a : R ≤ x/d := (le_div_iff₀ dp).mpr (by linarith [(lt_div_iff₀ hr).mp hd.2])
  have f := (norm_add_le z (prim g (x/d))).trans
    (add_le_add le_rfl (prim_tail g hr a))
  have s : √d*√(x/d) = √x := by rw [← Real.sqrt_mul dp.le,mul_div_cancel₀ _ dp.ne']
  unfold raw
  linarith only [b,u,mul_le_mul_of_nonneg_left f (Real.sqrt_nonneg d),
    congrArg (fun y => y*tail g R) s]

theorem damp_weight_small {m : ℝ → ℝ} (hm : BddM m)
    (hb : ∀ x > 0, |m x| ≤ 44) (ht : ∀ x > 0, x^2*|m x| ≤ 44) (z : ℂ) (g : L2) :
    Tendsto (fun d => √d * ‖mulL m (H1.toL2 (damp d z g))‖) (𝓝[>] 0) (𝓝 0) := by
  let C := 88*(‖z‖+2*‖g‖)
  have cp : 0 ≤ C := by unfold C; positivity
  let f := fun (d x : ℝ) => (√d * ‖raw d z g x‖ * |m x| * cut d x)^2
  have j : Integrable (fun x : ℝ => (C/(1+|x|))^2) μp := by
    have c : Continuous (fun x : ℝ => C/(1+|x|)) :=
      continuous_const.div (continuous_const.add continuous_abs)
        (fun x => (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)).ne')
    have a := memLp_of_bound c (K := C) (fun x hx => by
      rw [abs_of_nonneg hx,abs_of_nonneg (by positivity)]
      exact (mul_div_cancel₀ _ (by positivity)).le)
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs,IntegrableOn,μp] using sq_intA a
  have t : Tendsto (fun d => ∫ x, f d x ∂μp) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μp)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (C/(1+|x|))^2)
    · refine Eventually.of_forall fun d => ?_
      exact ((((aestronglyMeasurable_const.mul (raw_cont d z g).norm.aestronglyMeasurable).mul
        hm.meas.norm).mul (cut_cont d).aestronglyMeasurable).pow 2)
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with d hd
      refine ae_μp fun x hx => ?_
      have dp := hd.1
      have a : √d*‖raw d z g x‖ ≤ ‖z‖ + √x*‖g‖ := by
        have b := (norm_add_le z (prim g (x/d))).trans
          (add_le_add le_rfl (prim_bound g (by positivity : 0 ≤ x/d)))
        have e : √d*√(x/d) = √x := by rw [← Real.sqrt_mul dp.le,mul_div_cancel₀ _ dp.ne']
        unfold raw
        linarith only [mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg d),
          mul_le_of_le_one_left (norm_nonneg z) (Real.sqrt_le_one.mpr hd.2),
          congrArg (· * ‖g‖) e]
      have b : (1+x)*|m x| ≤ 88 := by
        rcases le_total x 1 with h|h
        · linarith [hb x hx,mul_le_mul_of_nonneg_right h (abs_nonneg (m x))]
        linarith [ht x hx,mul_le_mul_of_nonneg_right (show 1+x ≤ 2*x^2 by nlinarith)
          (abs_nonneg (m x))]
      have l : (1+x)*√x*|m x| ≤ 176 := by
        have r : (1+x)*√x ≤ 2+2*x^2 := by
          nlinarith [Real.sq_sqrt hx.le,sq_nonneg (1+x-√x),sq_nonneg (x-1)]
        linarith [mul_le_mul_of_nonneg_right r (abs_nonneg (m x)),hb x hx,ht x hx]
      dsimp only [f]
      rw [Real.norm_of_nonneg (sq_nonneg _),abs_of_pos hx]
      have y := cut_pos d x
      apply pow_le_pow_left₀ (by positivity)
      refine (mul_le_of_le_one_right (by positivity) (cut_le dp hx.le)).trans ?_
      rw [le_div_iff₀ (by positivity)]
      unfold C
      linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ |m x| * (1+x) by positivity),
        mul_le_mul_of_nonneg_right b (norm_nonneg z),mul_le_mul_of_nonneg_right l (norm_nonneg g)]
    · exact j
    exact ae_μp fun x hx => by
      have u : Tendsto (fun d => cut d x) (𝓝[>] 0) (𝓝 (cut 0 x)) :=
        (show Continuous (fun d => cut d x) by unfold cut; fun_prop).continuousWithinAt
      simpa [f] using (((raw_small z g hx).mul_const |m x|).mul u).pow 2
  rw [integral_zero] at t
  have a := t.sqrt
  rw [Real.sqrt_zero] at a
  refine a.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  symm
  have dp : 0 < d := hd
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √d*‖mulL m (H1.toL2 (damp d z g))‖),
    mul_pow,L2.norm_sq,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [mulL_ae hm (H1.toL2 (damp d z g)),H1.ae_eq (damp d z g),ae_μp_pos]
    with x b c hx
  rw [b,c,damp_f dp _ _ hx.le,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_of_nonneg (cut_pos _ _).le]
  unfold f; ring

end Stagnation.Grow
