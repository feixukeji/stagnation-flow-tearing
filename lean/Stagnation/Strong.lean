import MathlibImports
import Stagnation.Stretch

/-! Strong continuity of dilation on L² and H¹. No moment condition on
the derivative of the data is used. -/
open Set MeasureTheory Filter Topology Tearing
noncomputable section
namespace Stagnation.Wave

def dil (t : ℝ) := D (Real.exp_pos t)

theorem dil_dist (u v : LLn) (t : ℝ) :
    dist (dil t u) (dil t v) = √(Real.exp t)⁻¹ * dist u v := by
  have e : dil t u - dil t v = dil t (u-v) := by
    apply Lp.ext
    unfold dil
    have ht := Real.exp_pos t
    filter_upwards [Lp.coeFn_sub (D ht u) (D ht v), D_ae ht u,D_ae ht v,
      D_ae ht (u-v),dilate_ae ht (Lp.coeFn_sub u v)] with x a b c d f
    rw [a,Pi.sub_apply,b,c,d,f]; rfl
  rw [dist_eq_norm,dist_eq_norm,e]
  have h := congrArg Real.sqrt (D_sq (Real.exp_pos t) (u-v))
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by positivity),Real.sqrt_sq
    (norm_nonneg _)] at h
  exact h

theorem dil_compact {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    (cg : Continuous g) (sg : HasCompactSupport g) :
    Continuous (fun t => dil t (hg.toLp g)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨R,hR,b⟩ := Line.bounded_support sg
  let B := R / Real.exp (a-1)
  have p : 0 < B := by unfold B; positivity
  let f := fun (t x : ℝ) => ‖g (Real.exp t*x)-g (Real.exp a*x)‖^2
  have c : Continuous (Function.uncurry f) := by
    change Continuous (fun w : ℝ × ℝ => ‖g (Real.exp w.1*w.2)-g (Real.exp a*w.2)‖^2)
    fun_prop
  have ci : Continuous (fun t => ∫ x in (-B)..B, f t x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) c _ _
  have eq : ∀ᶠ t in 𝓝 a,
      ‖dil t (hg.toLp g) - dil a (hg.toLp g)‖^2 = ∫ x in (-B)..B, f t x := by
    filter_upwards [lt_mem_nhds (show a-1<a by linarith)] with t ht
    rw [LL_sq,intervalIntegral.integral_of_le (neg_le_self p.le)]
    have z : ∀ x ∉ Ioc (-B) B, f t x = 0 := by
      intro x hx
      have h : B ≤ |x| := le_of_not_gt fun h => hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
      have w : ∀ y : ℝ, a-1 ≤ y → g (Real.exp y*x) = 0 := by
        intro y hy
        apply b
        rw [abs_mul,abs_of_pos (Real.exp_pos y),mul_comm]
        exact ((div_le_iff₀ (Real.exp_pos _)).mp h).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (abs_nonneg _))
      simp [f,w t ht.le,w a (by linarith)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero z]
    apply integral_congr_ae
    unfold dil
    filter_upwards [Lp.coeFn_sub (D (Real.exp_pos t) (hg.toLp g)) (D (Real.exp_pos a) (hg.toLp g)),
      D_ae (Real.exp_pos t) (hg.toLp g),D_ae (Real.exp_pos a) (hg.toLp g),
      dilate_ae (Real.exp_pos t) hg.coeFn_toLp,dilate_ae (Real.exp_pos a) hg.coeFn_toLp]
      with x h h1 h2 h3 h4
    rw [h,Pi.sub_apply,h1,h2,h3,h4]
  have e : (∫ x in (-B)..B, f a x) = 0 := by simp [f]
  have h := (ci.tendsto a).sqrt
  rw [e,Real.sqrt_zero] at h
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  exact h.congr' (eq.mono fun _ he => by rw [← he,Real.sqrt_sq (norm_nonneg _)])

theorem LL_approx (u : LLn) {ε : ℝ} (he : 0 < ε) :
    ∃ v : LLn, dist u v ≤ ε ∧ Continuous (fun t => dil t v) := by
  have hu : MemLp u (ENNReal.ofReal 2) volume := by simpa using LLn.memLp u
  obtain ⟨g,s,b,c,m⟩ := hu.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num) (sq_pos_of_pos he)
  have g2 : MemLp g 2 volume := by simpa using m
  refine ⟨g2.toLp _,?_,dil_compact g2 c s⟩
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ he.le
  rw [LL_sq]
  refine le_trans (le_of_eq ?_) b
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u (g2.toLp _),g2.coeFn_toLp] with x h k
  rw [h,Pi.sub_apply,k,Real.rpow_two]

theorem dil_cont (u : LLn) : Continuous (fun t => dil t u) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let C := √(Real.exp a)⁻¹ + 1
  have cp : 0 < C := by unfold C; positivity
  have ca : √(Real.exp a)⁻¹ < C := by unfold C; linarith
  have cf : Continuous (fun t => √(Real.exp t)⁻¹) := (Real.continuous_exp.inv₀ (fun _ => (Real.exp_pos _).ne')).sqrt
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨v,b,c⟩ := LL_approx u (show 0 < ε/(4*C) by positivity)
  have w : C*dist u v ≤ ε/4 := by
    rw [le_div_iff₀ (by positivity)] at b; linarith
  have ev : ∀ᶠ t in 𝓝 a, dist (dil t u) (dil a u) < ε := by
    filter_upwards [cf.continuousAt.eventually (gt_mem_nhds ca),
      c.continuousAt.eventually (Metric.ball_mem_nhds (dil a v) (half_pos he))] with t h1 h2
    have q : dist (dil t v) (dil a v) < ε/2 := Metric.mem_ball.mp h2
    refine lt_of_le_of_lt (dist_triangle4 _ (dil t v) (dil a v) _) ?_
    rw [dist_comm (dil a v),dil_dist,dil_dist]
    linarith [mul_lt_mul_of_pos_right ca (by norm_num : 0 < (1:ℝ)),
      mul_le_mul_of_nonneg_right ca.le (dist_nonneg (x := u) (y := v)),
      mul_le_mul_of_nonneg_right h1.le (dist_nonneg (x := u) (y := v))]
  obtain ⟨d,hd,e⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨d,hd,fun _ h => e h⟩

theorem dil_joint {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ} {v : Z → LLn}
    (ht : Continuous t) (hv : Continuous v) : Continuous (fun z => dil (t z) (v z)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have a := ((dil_cont (v x)).comp ht).tendsto x
  have c := ((Real.continuous_exp.comp ht).inv₀ (fun _ => (Real.exp_pos _).ne')).sqrt
  have b := (c.tendsto x).mul ((hv.tendsto x).dist (tendsto_const_nhds (x := v x)))
  rw [dist_self,mul_zero] at b
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => dist_triangle _ (dil (t z) (v x)) _) ?_
  simp_rw [dil_dist]
  have e := b.add (tendsto_iff_dist_tendsto_zero.mp a)
  rw [zero_add] at e
  exact e

end Stagnation.Wave
