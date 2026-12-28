import MathlibImports
import Stagnation.Decay

/-! Continuity at the neutral line and sign at infinity. Two applications
of the mean value theorem and an integrating factor replace asymptotic
expansions for the sign of the potential. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation

theorem V_cont : Continuous V := by
  have a : Continuous (dslope G 0) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases eq_or_ne x 0 with rfl|h
    · exact continuousAt_dslope_same.mpr (G_deriv _).differentiableAt
    exact (continuousAt_dslope_of_ne h).mpr G_cont.continuousAt
  have b : ∀ x, dslope G 0 x ≠ 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx,dslope_same,dG_eq]
    rw [dslope_of_ne _ hx,slope_def_field,G_zero,sub_zero,sub_zero]
    apply div_ne_zero _ hx
    rcases lt_or_gt_of_ne hx with h|h
    · have := G_pos (neg_pos.mpr h)
      rw [G_odd] at this
      exact ne_of_lt (neg_pos.mp this)
    exact (G_pos h).ne'
  have e : V = fun x => 1 + deriv G x / dslope G 0 x := by
    funext x
    by_cases hx : x = 0
    · norm_num [hx,V,dG_eq]
    rw [V,if_neg hx,logD,dslope_of_ne _ hx,slope_def_field,G_zero,sub_zero,sub_zero]
    rw [div_div_eq_mul_div]; ring
  rw [e]
  exact continuous_const.add (dG_cont.div a b)

theorem G_vanish : Tendsto G atTop (𝓝 0) := by
  have a : Tendsto (fun x : ℝ => 2/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun _ h => (G_pos h).le) ?_ a
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [le_div_iff₀ hx,mul_comm]; exact G_tail hx

theorem dG_vanish : Tendsto (deriv G) atTop (𝓝 0) := by
  have a : Tendsto (fun x : ℝ => 10/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ a
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.norm_eq_abs,le_div_iff₀ hx,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (x-1)]) (abs_nonneg _))
    (dG_bound hx.le)

private theorem forward_sign {u : ℝ → ℝ} {a : ℝ} (d : Differentiable ℝ u)
    (h : ∀ x ≥ a, 0 ≤ deriv u x + x*u x) (ha : 0 < u a) :
    ∀ x ≥ a, 0 < u x := by
  let f := fun t => Real.exp (t^2/2)*u t
  have der : ∀ t, HasDerivAt f (Real.exp (t^2/2)*(deriv u t + t*u t)) t := by
    intro t
    exact ((((hd_sq t).div_const 2).exp).fun_mul (d t).hasDerivAt).congr_deriv (by ring)
  have m : MonotoneOn f (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(der t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (h t (interior_subset ht))
  intro x hx
  have e := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  exact pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) ha).trans_le e) (Real.exp_pos _).le

theorem dG_negative : ∃ r > 0, ∀ x ≥ r, deriv G x < 0 := by
  obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop 1).and
    (G_vanish.eventually (gt_mem_nhds (G_pos one_pos)))).exists
  obtain ⟨r,hr,e⟩ := exists_deriv_eq_slope G hb G_cont.continuousOn
    (fun t _ => (G_deriv t).differentiableAt.differentiableWithinAt)
  have hp := one_pos.trans hr.1
  have hn : deriv G r < 0 := e.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hb))
  have d : Differentiable ℝ (fun x => -deriv G x) := fun x => (G_second x).neg.differentiableAt
  have c : ∀ x ≥ r, 0 ≤ deriv (fun t => -deriv G t) x + x*(-deriv G x) := by
    intro x hx
    rw [((G_second x).fun_neg).deriv]
    linarith [G_pos (hp.trans_le hx)]
  exact ⟨r,hp,fun x hx => neg_pos.mp (forward_sign d c (neg_pos.mpr hn) _ hx)⟩

theorem dddG (x : ℝ) :
    HasDerivAt (deriv (deriv G)) (-2*deriv G x - x*deriv (deriv G) x) x := by
  rw [show deriv (deriv G) = _ from funext ddG_eq]
  have d : HasDerivAt G (deriv G x) x := by rw [dG_eq]; exact G_deriv _
  exact (d.fun_neg.fun_sub ((hasDerivAt_id' x).fun_mul (G_second x))).congr_deriv (by ring)

theorem V_negative : ∃ R ≥ 2, ∀ x ≥ R, V x < 0 := by
  obtain ⟨r,hr,h⟩ := dG_negative
  obtain ⟨b,hb,h'⟩ := ((eventually_gt_atTop r).and
    (dG_vanish.eventually (lt_mem_nhds (h r le_rfl)))).exists
  obtain ⟨a,ha,e⟩ := exists_deriv_eq_slope (deriv G) hb dG_cont.continuousOn
    (fun t _ => (G_second t).differentiableAt.differentiableWithinAt)
  have ap : 0 < deriv (deriv G) a :=
    (div_pos (sub_pos.mpr h') (sub_pos.mpr hb)).trans_eq e.symm
  have d : Differentiable ℝ (deriv (deriv G)) := fun x => (dddG x).differentiableAt
  have c : ∀ x ≥ a, 0 ≤ deriv (deriv (deriv G)) x + x*deriv (deriv G) x := by
    intro x hx
    rw [(dddG x).deriv]
    linarith [h x (ha.1.le.trans hx)]
  refine ⟨max 2 a,le_max_left _ _,fun x hx => ?_⟩
  have hx' := (le_max_right _ _).trans hx
  have g := forward_sign d c ap x hx'
  have xp := (hr.trans ha.1).trans_le hx'
  rw [V_mul x xp] at g
  exact neg_of_mul_neg_left (neg_pos.mp g) (G_pos xp).le

end Stagnation
