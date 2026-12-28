import MathlibImports
import Stagnation.Minimize

/-! The viscous dispersion function. Convexity of H(√s) supplies continuity
without differentiating the minimizing pair. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation
variable {P l μ : ℝ}

theorem Layer.nonzero (U : Layer P) : U.w ≠ 0 ∨ U.q ≠ 0 := by
  by_contra! h
  have hz : (fun _ : ℝ => (0:ℂ)) =ᵐ[μp] fun x => U.p + x + prim U.g x := by
    have e := U.flux
    rw [h.1,h.2] at e
    have z : ((0:L2) : ℝ → ℂ) =ᵐ[μp] (fun _ => 0) := Lp.coeFn_zero _ _ _
    filter_upwards [e,z] with x hx hx'
    rw [hx', prim_congr z] at hx
    simpa [prim] using hx
  have c : Continuous (fun x : ℝ => U.p + x + prim U.g x) :=
    (continuous_const.add Complex.continuous_ofReal).add (prim_continuous (L2.memLp _))
  have all := H1.eqOn_of_ae continuousOn_const c.continuousOn hz
  have p : U.p = 0 := by simpa [prim] using (all 0 le_rfl).symm
  let y := ‖U.g‖+1
  have hy : 0 < y := by unfold y; positivity
  have ey : prim U.g (y^2) = -((y^2 : ℝ):ℂ) := by
    have a := all (y^2) (sq_nonneg _)
    rw [p,zero_add,add_comm] at a
    exact eq_neg_of_add_eq_zero_left a.symm
  have b := norm_prim_sub_le (L2.memLp U.g) le_rfl (sq_nonneg y)
  rw [ey, prim_zero_right, sub_zero, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), sub_zero, Real.sqrt_sq hy.le, ← L2.norm_sq,
    Real.sqrt_sq (norm_nonneg _)] at b
  unfold y at b
  nlinarith [norm_nonneg U.g]

theorem H_anti (hP : 0 ≤ P) : StrictAntiOn (H P) (Ioi 0) := by
  intro a ha b hb hab
  have ha : 0 < a := ha
  have hb : 0 < b := hb
  obtain ⟨U, hU,-⟩ := Layer.minimum hP hb
  have e := H_ge hP ha U
  have s : a*‖U.w‖^2 + a^2*‖U.q‖^2 < b*‖U.w‖^2 + b^2*‖U.q‖^2 := by
    rcases U.nonzero with h|h
    · have := norm_pos_iff.mpr h
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hab (by positivity))
        (by gcongr)
    · have := norm_pos_iff.mpr h
      exact add_lt_add_of_le_of_lt (by gcongr) (mul_lt_mul_of_pos_right (by gcongr)
        (by positivity))
  unfold Layer.cost at hU e
  linarith [show P*a*‖U.r‖^2 ≤ P*b*‖U.r‖^2 by gcongr]

theorem H_convex (hP : 0 ≤ P) : ConvexOn ℝ (Ioi 0) (fun s => H P (√s)) := by
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : 0 < a*x+b*y := (convex_Ioi (0:ℝ)) hx hy ha hb hab
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  have hs := Real.strictConcaveOn_sqrt.concaveOn.2 (mem_Ici.2 hx.le)
    (mem_Ici.2 hy.le) ha hb hab
  simp only [smul_eq_mul] at hs ⊢
  apply H_le (Real.sqrt_pos.2 hz)
  intro U
  have e1 := mul_le_mul_of_nonneg_left (H_ge hP (Real.sqrt_pos.2 hx) U) ha
  have e2 := mul_le_mul_of_nonneg_left (H_ge hP (Real.sqrt_pos.2 hy) U) hb
  refine le_trans ?_ (add_le_add e1 e2)
  unfold Layer.cost
  rw [Real.sq_sqrt hz.le, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have e3 := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ ‖U.w‖^2 + P*‖U.r‖^2 by positivity)
  linarith [congrArg (fun z => z * (-2 * U.p.re + ‖U.g‖^2)) hab]

theorem H_cont (hP : 0 ≤ P) : ContinuousOn (H P) (Ioi 0) := by
  have c := (H_convex hP).continuousOn isOpen_Ioi
  have c' := c.comp (show ContinuousOn (fun s : ℝ => s^2) (Ioi 0) by fun_prop)
    (show MapsTo (fun s : ℝ => s^2) (Ioi 0) (Ioi 0) from
      fun x h => mem_Ioi.2 (sq_pos_of_pos (mem_Ioi.mp h)))
  apply c'.congr
  intro s hs
  simp only [Function.comp_apply, Real.sqrt_sq (le_of_lt hs)]

theorem H_top (hP : 0 ≤ P) : Tendsto (H P) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun A => ?_
  obtain ⟨l,ha,hl⟩ := ((Hd_tendsto.eventually_ge_atTop (A+1)).and self_mem_nhdsWithin).exists
  have hl : 0 < l := hl
  obtain ⟨U,hU⟩ := Layer.trial P hl
  have c : Continuous (fun x => Layer.cost x U) := by unfold Layer.cost; fun_prop
  have t : Layer.cost 0 U < -A := by
    unfold Layer.cost at hU ⊢
    linarith [show 0 ≤ l*‖U.w‖^2 by positivity, show 0 ≤ l^2*‖U.q‖^2 by positivity]
  filter_upwards [self_mem_nhdsWithin,
    (c.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).eventually (gt_mem_nhds t)]
    with x hx h
  exact le_trans (by linarith : A ≤ -Layer.cost x U) (H_ge hP hx U)

theorem root_spec (hP : 0 ≤ P) (hμ : 0 ≤ μ) :
    0 < root P μ ∧ root P μ ≤ 1 ∧ H P (root P μ) = μ := by
  obtain ⟨a,ha,ha'⟩ := (((H_top hP).eventually_ge_atTop μ).and (Ioo_mem_nhdsGT one_pos)).exists
  have h1 : H P 1 ≤ μ := (H_le_Hd hP one_pos).trans (Hd_one.le.trans hμ)
  obtain ⟨l,hl,e⟩ := intermediate_value_Icc' ha'.2.le
    ((H_cont hP).mono fun _ h => ha'.1.trans_le h.1) (show μ ∈ Icc _ _ from ⟨h1,ha⟩)
  have hp := ha'.1.trans_le hl.1
  have he : IsGreatest {x : ℝ | 0 < x ∧ μ ≤ H P x} l := by
    refine ⟨⟨hp,e.ge⟩,fun x hx => le_of_not_gt fun h => ?_⟩
    exact (H_anti hP hp hx.1 h).not_ge (e.le.trans hx.2)
  rw [root, he.csSup_eq]
  exact ⟨hp,hl.2,e⟩

theorem root_unique (hP : 0 ≤ P) (hμ : 0 ≤ μ) (hl : 0 < l) (he : H P l = μ) :
    l = root P μ :=
  (H_anti hP).injOn hl (root_spec hP hμ).1 (he.trans (root_spec hP hμ).2.2.symm)

theorem root_anti (hP : 0 ≤ P) : StrictAntiOn (root P) (Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨a,-,ha⟩ := root_spec hP hx
  obtain ⟨b,-,hb⟩ := root_spec hP hy
  by_contra! h
  have : H P (root P y) ≤ H P (root P x) := (H_anti hP).antitoneOn a b h
  linarith

theorem root_cont (hP : 0 ≤ P) : ContinuousOn (root P) (Ici 0) := by
  intro x hx
  obtain ⟨a,-,ha⟩ := root_spec hP hx
  apply tendsto_order.2
  constructor
  · intro y hy
    have b : 0 < max y (root P x/2) := lt_max_of_lt_right (half_pos a)
    have by' := max_lt hy (half_lt_self a)
    have t : H P (root P x) < H P (max y (root P x/2)) := (H_anti hP b a by')
    rw [ha] at t
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds t)] with z hz h
    obtain ⟨c,-,hc⟩ := root_spec hP hz
    exact lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge fun h' =>
      (not_le_of_gt h) (((H_anti hP).antitoneOn c b h').trans hc.le))
  · intro y hy
    have b := a.trans hy
    have t : H P y < H P (root P x) := H_anti hP a b hy
    rw [ha] at t
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds t)] with z hz h
    obtain ⟨c,-,hc⟩ := root_spec hP hz
    exact lt_of_not_ge fun h' => (not_le_of_gt h) (hc.ge.trans ((H_anti hP).antitoneOn b c h'))

theorem root_zero (hμ : 0 ≤ μ) : root 0 μ = lam μ :=
  (root_unique le_rfl hμ (lam_spec hμ).1
    ((H_zero (lam_spec hμ).1).trans (lam_spec hμ).2.2)).symm

theorem root_origin : root 0 0 = 1 :=
  (root_unique le_rfl le_rfl one_pos ((H_zero one_pos).trans Hd_one)).symm

end Stagnation
