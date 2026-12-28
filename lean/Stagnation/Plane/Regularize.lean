import MathlibImports
import Stagnation.Plane.Rates

/-! Spatial regularization as a Bochner integral of the translation
representation. Only translation differences of the kernel are
differentiated. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {f : Plane → ℝ} {ε : ℝ}

def reg (ε : ℝ) (f : Plane → ℝ) (v : Field) :=
  ∫ z, f z • move (ε • z) v

theorem reg_int (h : Smooth f) (ε : ℝ) (v : Field) :
    Integrable (fun z => f z • move (ε • z) v) := by
  have i := h.1.continuous.smul ((move_cont v).comp
    (show Continuous (fun z : Plane => ε • z) by fun_prop))
  exact i.integrable_of_hasCompactSupport (h.2.smul_right (f' := fun z => move (ε • z) v))

theorem reg_cont (h : Smooth f) (ε : ℝ) : Continuous (reg ε f) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  let B := ∫ z, ‖f z‖
  have l : Tendsto (fun w => B*‖w-v‖) (𝓝 v) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 v)).sub_const v).norm.const_mul B)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) l
  rw [reg,reg,← integral_sub (reg_int h ε w) (reg_int h ε v)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  unfold B
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [← smul_sub,← map_sub,norm_smul,move_norm]

theorem reg_comm (h : Smooth f) (ε : ℝ) (A : EndV) (v : Field) :
    reg ε f (liftV A v) = liftV A (reg ε f v) := by
  rw [reg,reg,← (liftV A).integral_comp_comm (reg_int h _ _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by simp only [liftV_move,map_smul]

theorem reg_sol (h : Smooth f) (ε : ℝ) (v : Field) (hv : v ∈ sol) :
    reg ε f v ∈ sol := by
  apply sol_test.mpr
  intro a p
  rw [reg,← integral_inner (reg_int h _ _)]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun z => by
    simp only [real_inner_smul_right,sol_test.mp (move_sol hv _) p,mul_zero,Pi.zero_apply])

theorem reg_zero (ε : ℝ) (f : Plane → ℝ) : reg ε f 0 = 0 := by simp [reg]

theorem reg_bound (h : Smooth f) (ε : ℝ) (v : Field) :
    ‖reg ε f v‖ ≤ (∫ z, ‖f z‖)*‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul,move_norm,integral_mul_const]

theorem reg_limit (h : Smooth f) (v : Field) :
    Tendsto (fun ε => reg ε f v) (𝓝[>] 0) (𝓝 ((∫ z, f z) • v)) := by
  rw [← integral_smul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖*‖v‖)
    (Eventually.of_forall fun ε => (reg_int h ε v).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by rw [norm_smul,move_norm])
    ((h.1.continuous.integrable_of_hasCompactSupport h.2).norm.mul_const _) ?_
  refine Eventually.of_forall fun z => ?_
  have c : Continuous (fun ε : ℝ => f z • move (ε • z) v) := by
    have := move_cont v; fun_prop
  simpa only [zero_smul,move_zero] using
    ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))

theorem mollifier : ∃ f : Plane → ℝ, Smooth f ∧ 0 < ∫ z, f z := by
  obtain ⟨f,_,hf,a,b,c⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Metric.ball_mem_nhds (0:Plane) one_pos)
  exact ⟨f,⟨a,hf⟩,a.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf
    (fun x => (b (mem_range_self x)).1) (c.trans_ne one_ne_zero)⟩

theorem compact_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : ℝ → Plane → E} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (c : ∀ s ∈ Icc a b, Continuous (u s))
    (d : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ (univ : Set Plane)))
    (e : ∀ s ∈ Icc a b, ∀ z, HasDerivAt (fun r => u r z) (v s z) s)
    {K : Set Plane} (k : IsCompact K)
    (g : ∀ s ∈ Icc a b, ∀ z ∉ K, u s z = 0 ∧ v s z = 0) :
    HasDerivAt (fun r => ∫ z, u r z) (∫ z, v t z) t := by
  have m := Ioo_subset_Icc_self ht
  have j : Continuous (v t) := d.comp_continuous
    ((continuous_const (y := t)).prodMk continuous_id) (fun _ => ⟨m,mem_univ _⟩)
  obtain ⟨M,l⟩ := (isCompact_Icc.prod k).exists_bound_of_continuousOn
    (d.mono (prod_mono Subset.rfl (subset_univ K)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := u) (F' := v)
    (Icc_mem_nhds ht.1 ht.2)
    ((eventually_mem_set.mpr (Icc_mem_nhds ht.1 ht.2)).mono
      fun s hs => (c s hs).aestronglyMeasurable)
    ((c t m).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact k
      (fun z hz => by_contra fun h => hz (g t m z h).1))) j.aestronglyMeasurable ?_
    ((integrable_indicator_iff k.measurableSet).mpr
      (integrableOn_const (C := M) k.measure_lt_top.ne))
    (Eventually.of_forall fun z s hs => e s hs z)).2
  refine Eventually.of_forall fun z s hs => ?_
  by_cases p : z ∈ K
  · rw [indicator_of_mem p]; exact l (s,z) ⟨hs,p⟩
  rw [indicator_of_notMem p,(g s hs z p).2,norm_zero]

def SpatialDeriv (a : Plane) (v w : Field) :=
  HasDerivAt (fun t : ℝ => move (t • a) v) w 0

theorem reg_deriv (h : Smooth f) (a : Plane) (v : Field) (p : 0 < ε) :
    SpatialDeriv a (reg ε f v) ((-ε⁻¹) • reg ε (dir a f) v) := by
  let G := fun (t : ℝ) (z : Plane) => z - (t/ε) • a
  let u := fun (t : ℝ) (z : Plane) => f (G t z) • move (ε • z) v
  let w := fun (t : ℝ) (z : Plane) => (-ε⁻¹*dir a f (G t z)) • move (ε • z) v
  have e (t : ℝ) : move (t • a) (reg ε f v) = ∫ z, u t z := by
    rw [reg,← (move _).integral_comp_comm (reg_int h ε v),
      ← integral_add_right_eq_self (u t) ((t/ε) • a)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp only [u,G,add_sub_cancel_right,map_smul,move_add,smul_add,smul_smul,
      mul_div_cancel₀ _ p.ne']
  let K := tsupport f ∪ tsupport (dir a f)
  let F := fun z : ℝ × Plane => z.2 + (z.1/ε) • a
  have c : IsCompact K := h.2.isCompact.union (h.d a).2.isCompact
  have i : IsCompact (F '' (Icc (-1) 1 ×ˢ K)) :=
    (isCompact_Icc.prod c).image (by unfold F; fun_prop)
  have j : Continuous (dir a f) := (h.d a).1.continuous
  have b := move_cont v
  have m := h.1.continuous
  have d := compact_param (u := u) (v := w) (show (0:ℝ) ∈ Ioo (-1) 1 by norm_num)
    (fun s _ => by unfold u G; fun_prop)
    (by unfold Function.uncurry w G; fun_prop) (fun s _ z => by
      have l := (((hasDerivAt_id' s).div_const ε).smul_const a).const_sub z
      have r := ((h.1.differentiable (by simp) (G s z)).hasFDerivAt.comp_hasDerivAt s l)
      refine (r.smul_const _).congr_deriv ?_
      simp [dir,w,map_smul,smul_eq_mul]) i (fun s hs z hz => by
        have l : G s z ∉ K := fun h => hz ⟨(s,G s z),⟨hs,h⟩,by simp [F,G]⟩
        have g1 := image_eq_zero_of_notMem_tsupport
          (show G s z ∉ tsupport f from fun i => l (Or.inl i))
        have g2 := image_eq_zero_of_notMem_tsupport
          (show G s z ∉ tsupport (dir a f) from fun i => l (Or.inr i))
        simp [u,w,g1,g2])
  unfold SpatialDeriv
  simp_rw [e]
  refine d.congr_deriv ?_
  simp [w,G,reg,← smul_smul,integral_neg,integral_smul]

end Stagnation.Cartesian
