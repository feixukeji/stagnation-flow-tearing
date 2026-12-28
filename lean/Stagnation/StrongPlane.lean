import Stagnation.Physical

/-! Strong continuity of the longitudinal stretch in real physical L². -/
open Set Filter Topology MeasureTheory Tearing
noncomputable section
namespace Stagnation.Slices

def shift (t : ℝ) := scaleL one_pos (Real.exp_pos t)

theorem shift_dist (t : ℝ) (u v : Field) :
    dist (shift t u) (shift t v) = √(Real.exp t)⁻¹ * dist u v := by
  rw [dist_eq_norm,dist_eq_norm, ← map_sub]
  have e := congrArg Real.sqrt (scale_sq one_pos (Real.exp_pos t) (u-v))
  rw [Real.sqrt_sq (norm_nonneg _),one_mul,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)] at e
  exact e

theorem shift_compact {g : Plane → Vec} (hg : MemLp g 2 volume)
    (cg : Continuous g) (sg : HasCompactSupport g) :
    Continuous (fun t => shift t (hg.toLp g)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨R,hR⟩ := sg.isCompact.isBounded.subset_ball 0
  obtain ⟨M,hM⟩ := sg.exists_bound_of_continuous cg
  let B := max R (R/Real.exp (a-1))
  let K := Metric.closedBall (0:Plane) B
  have k : IsCompact K := isCompact_closedBall _ _
  let f := fun (t : ℝ) (x : Plane) =>
    ‖g (scale 1 (Real.exp t) x)-g (scale 1 (Real.exp a) x)‖^2
  have c : ∀ x, Continuous (fun t => f t x) := by
    intro x
    unfold f
    have d : Continuous (fun t => scale 1 (Real.exp t) x) := by
      change Continuous (fun t => (1*x.1,Real.exp t*x.2))
      fun_prop
    exact ((cg.comp d).sub continuous_const).norm.pow 2
  have l : Tendsto (fun t => ∫ x, f t x) (𝓝 a) (𝓝 (∫ _ : Plane, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ => (M+M)^2))
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t =>
        (((cg.comp (show Continuous (scale 1 (Real.exp t)) by unfold scale; fun_prop)).sub
          (cg.comp (show Continuous (scale 1 (Real.exp a)) by unfold scale; fun_prop))).norm.pow 2).aestronglyMeasurable
    · filter_upwards [lt_mem_nhds (show a-1<a by linarith)] with t ht
      refine Eventually.of_forall fun x => ?_
      unfold f
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases p : x ∈ K
      · rw [indicator_of_mem p]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_le (hM _) (hM _)) 2
      have z : ∀ s ≥ a-1, g (scale 1 (Real.exp s) x) = 0 := by
        intro s hs
        apply image_eq_zero_of_notMem_tsupport
        intro h
        have b := hR h
        rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at b
        change ‖(1:ℝ)*x.1‖ < R ∧ ‖Real.exp s*x.2‖ < R at b
        rw [one_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le] at b
        apply p
        unfold K; rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
        refine max_le (b.1.le.trans (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
        rw [le_div_iff₀ (Real.exp_pos _),mul_comm]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (norm_nonneg _)).trans b.2.le
      rw [indicator_of_notMem p,z t ht.le,z a (by linarith)]
      simp
    · exact (integrable_indicator_iff k.measurableSet).mpr
        (integrableOn_const k.measure_lt_top.ne)
    refine Eventually.of_forall fun x => ?_
    simpa [f] using (c x).tendsto a
  rw [integral_zero] at l
  have e := l.sqrt
  rw [Real.sqrt_zero] at e
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine e.congr fun t => ?_
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (shift t (hg.toLp g)) (shift a (hg.toLp g)),
    scaleF_ae one_pos (Real.exp_pos t) (hg.toLp g),scaleF_ae one_pos (Real.exp_pos a) (hg.toLp g),
    Measure.QuasiMeasurePreserving.ae (scale_null one_pos (Real.exp_pos t)) hg.coeFn_toLp,
    Measure.QuasiMeasurePreserving.ae (scale_null one_pos (Real.exp_pos a)) hg.coeFn_toLp]
    with x b m n h i
  rw [b,Pi.sub_apply]
  change f t x = ‖scaleF one_pos (Real.exp_pos t) (hg.toLp _) x -
    scaleF one_pos (Real.exp_pos a) (hg.toLp _) x‖^2
  rw [m,n,h,i]

theorem field_approx (u : Field) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Field, dist u v ≤ ε ∧ Continuous (fun t => shift t v) := by
  have hu : MemLp u (ENNReal.ofReal 2) volume := by simpa using Lp.memLp u
  obtain ⟨g,s,b,c,m⟩ := hu.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num) (sq_pos_of_pos he)
  have g2 : MemLp g 2 volume := by simpa using m
  refine ⟨g2.toLp _,?_,shift_compact g2 c s⟩
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ he.le
  rw [norm_sq]
  refine le_trans (le_of_eq ?_) b
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u (g2.toLp _),g2.coeFn_toLp] with x h k
  rw [h,Pi.sub_apply,k,Real.rpow_two]

theorem shift_cont (u : Field) : Continuous (fun t => shift t u) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let C := √(Real.exp a)⁻¹ + 1
  have cp : 0 < C := by unfold C; positivity
  have ca : √(Real.exp a)⁻¹ < C := by unfold C; linarith
  have cf : Continuous (fun t => √(Real.exp t)⁻¹) := (Real.continuous_exp.inv₀ (fun _ => (Real.exp_pos _).ne')).sqrt
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨v,b,c⟩ := field_approx u (show 0 < ε/(4*C) by positivity)
  have w : C*dist u v ≤ ε/4 := by
    rw [le_div_iff₀ (by positivity)] at b; linarith
  have ev : ∀ᶠ t in 𝓝 a, dist (shift t u) (shift a u) < ε := by
    filter_upwards [cf.continuousAt.eventually (gt_mem_nhds ca),
      c.continuousAt.eventually (Metric.ball_mem_nhds (shift a v) (half_pos he))] with t h1 h2
    have q : dist (shift t v) (shift a v) < ε/2 := Metric.mem_ball.mp h2
    refine lt_of_le_of_lt (dist_triangle4 _ (shift t v) (shift a v) _) ?_
    rw [dist_comm (shift a v),shift_dist,shift_dist]
    linarith [mul_lt_mul_of_pos_right ca (by norm_num : 0 < (1:ℝ)),
      mul_le_mul_of_nonneg_right ca.le (dist_nonneg (x := u) (y := v)),
      mul_le_mul_of_nonneg_right h1.le (dist_nonneg (x := u) (y := v))]
  obtain ⟨d,hd,e⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨d,hd,fun _ h => e h⟩

theorem shift_joint {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ} {v : Z → Field}
    (ht : Continuous t) (hv : Continuous v) : Continuous (fun z => shift (t z) (v z)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have a := ((shift_cont (v x)).comp ht).tendsto x
  have c := ((Real.continuous_exp.comp ht).inv₀ (fun _ => (Real.exp_pos _).ne')).sqrt
  have b := (c.tendsto x).mul ((hv.tendsto x).dist (tendsto_const_nhds (x := v x)))
  rw [dist_self,mul_zero] at b
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => dist_triangle _ (shift (t z) (v x)) _) ?_
  simp_rw [shift_dist]
  have e := b.add (tendsto_iff_dist_tendsto_zero.mp a)
  rw [zero_add] at e
  exact e

end Stagnation.Slices
