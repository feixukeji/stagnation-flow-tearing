import MathlibImports
import Stagnation.Grow.Geometry

/-! Weak limits of the four L² coordinates of the layer. Working along
one ultrafilter keeps all coordinates and real parameters synchronized. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
variable {ι : Type*} {F : Ultrafilter ι} {g : ι → L2} {v : L2}

theorem compact_lim {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {u : ι → X} (h : ∀ᶠ i in F, u i ∈ s) : ∃ x ∈ s, Tendsto u F (𝓝 x) :=
  hs.ultrafilter_le_nhds' (F.map u) h

theorem bounded_lim {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    {u : ι → X} {C : ℝ} (h : ∀ᶠ i in F, ‖u i‖ ≤ C) : ∃ x, Tendsto u F (𝓝 x) := by
  obtain ⟨x,-,e⟩ := compact_lim (F := F) (u := u) (isCompact_closedBall (0:X) C)
    (by simpa [Metric.mem_closedBall] using h)
  exact ⟨x,e⟩

structure Weak (F : Ultrafilter ι) (g : ι → L2) (v : L2) : Prop where
  bound : ∃ C, ∀ᶠ i in F, ‖g i‖ ≤ C
  eval : ∀ w : L2, Tendsto (fun i => ⟪g i,w⟫_ℂ) F (𝓝 ⟪v,w⟫_ℂ)

theorem weak_lim {C : ℝ} (h : ∀ᶠ i in F, ‖g i‖^2 ≤ C) : ∃ v, Weak F g v := by
  have b : ∀ᶠ i in F, ‖g i‖ ≤ √C := h.mono fun _ e => Real.le_sqrt_of_sq_le e
  have t (w : L2) : ∃ z, Tendsto (fun i => ⟪g i,w⟫_ℂ) F (𝓝 z) :=
    bounded_lim (C := √C*‖w‖) (b.mono fun i e =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _)))
  choose a ha using t
  let L : L2 →ₗ[ℂ] ℂ :=
    { toFun := a
      map_add' := by
        intro u v
        exact tendsto_nhds_unique (ha (u+v)) (((ha u).add (ha v)).congr fun i =>
          (inner_add_right _ _ _).symm)
      map_smul' := by
        intro c v
        exact tendsto_nhds_unique (ha (c • v)) (((ha v).const_mul c).congr fun i =>
          (inner_smul_right _ _ _).symm) }
  let M := L.mkContinuous (√C) (fun w =>
    le_of_tendsto (ha w).norm (b.mono fun i e =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))))
  refine ⟨(InnerProductSpace.toDual ℂ L2).symm M,⟨_,b⟩,fun w => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ha w

theorem Weak.lower (h : Weak F g v) {a : ι → ℝ} {b : ℝ} (t : Tendsto a F (𝓝 b))
    (u : ∀ᶠ i in F, ‖g i‖^2 ≤ a i) : ‖v‖^2 ≤ b := by
  have l := (Complex.continuous_re.continuousAt.tendsto.comp (h.eval v)).const_mul 2
  have e : 2*(⟪v,v⟫_ℂ).re ≤ b + ‖v‖^2 :=
    le_of_tendsto_of_tendsto l (t.add_const _) (u.mono fun i hi => by
      simp only [Function.comp_apply]
      linarith [sq_nonneg (‖g i‖-‖v‖),Complex.re_le_norm (⟪g i,v⟫_ℂ),
        norm_inner_le_norm (𝕜 := ℂ) (g i) v])
  rw [Comoving.re_self] at e
  linarith

theorem Weak.primitive (h : Weak F g v) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i => prim (g i) x) F (𝓝 (prim v x)) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp only [prim_zero_right]; exact tendsto_const_nhds
  have e (w : L2) : prim w x = (x:ℂ) * mnL x w := by
    rw [prim_of_nonneg w hx.le,intervalIntegral.integral_of_le hx.le,mnL_apply,
      integral_Ioc_eq_integral_Ioo,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hx.ne']
    simp
  have z := (InnerProductSpace.toDual ℂ L2).surjective (mnL x)
  obtain ⟨w,hw⟩ := z
  have d (u : L2) : prim u x = (x:ℂ) * conj ⟪u,w⟫_ℂ := by
    rw [e,← hw,InnerProductSpace.toDual_apply_apply,inner_conj_symm]
  simp_rw [d]
  exact (Complex.continuous_conj.continuousAt.tendsto.comp (h.eval w)).const_mul _

theorem Weak.moving (h : Weak F g v) {x : ι → ℝ} {y : ℝ}
    (t : Tendsto x F (𝓝 y)) (p : ∀ᶠ i in F, 0 ≤ x i) :
    Tendsto (fun i => prim (g i) (x i)) F (𝓝 (prim v y)) := by
  obtain ⟨C,b⟩ := h.bound
  have hy := ge_of_tendsto t p
  have e := (((t.sub_const y).abs).sqrt).mul_const C
  simp only [sub_self,abs_zero,Real.sqrt_zero,zero_mul] at e
  have a : Tendsto (fun i => prim (g i) (x i) - prim (g i) y) F (𝓝 0) := by
    refine squeeze_zero_norm' ?_ e
    filter_upwards [p,b] with i hi hb
    rcases le_total y (x i) with z|z
    · rw [abs_of_nonneg (sub_nonneg.mpr z)]
      have k := norm_prim_sub_le (L2.memLp (g i)) hy z
      rw [← L2.norm_sq,Real.sqrt_sq (norm_nonneg _)] at k
      exact k.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr z),norm_sub_rev]
    have k := norm_prim_sub_le (L2.memLp (g i)) hi z
    rw [← L2.norm_sq,Real.sqrt_sq (norm_nonneg _)] at k
    exact k.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
  simpa using a.add (h.primitive hy)

theorem uniform_local {f : ι → ℝ → ℂ} {a : ℝ → ℂ} (ca : Continuous a)
    (h : ∀ (x : ι → ℝ) (y : ℝ), Tendsto x F (𝓝 y) → (∀ᶠ i in F, 0 ≤ x i) →
      Tendsto (fun i => f i (x i)) F (𝓝 (a y))) {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ x ∈ Icc 0 R, ‖f i x - a x‖ ≤ ε := by
  by_contra h'
  have e := Ultrafilter.eventually_not.mpr h'
  have u (i : ι) : ∃ x ∈ Icc (0:ℝ) R, (∀ z ∈ Icc 0 R, ‖f i z - a z‖ ≤ ε) ∨
      ε < ‖f i x - a x‖ := by
    by_cases p : ∀ z ∈ Icc 0 R, ‖f i z - a z‖ ≤ ε
    · exact ⟨0,⟨le_rfl,hr.le⟩,Or.inl p⟩
    push Not at p
    obtain ⟨x,hx,h⟩ := p
    exact ⟨x,hx,Or.inr h⟩
  choose x hx t using u
  obtain ⟨y,-,b⟩ := compact_lim (F := F) (u := x) isCompact_Icc (Eventually.of_forall hx)
  have l := ((h x y b (Eventually.of_forall fun i => (hx i).1)).sub ((ca.tendsto y).comp b)).norm
  rw [sub_self,norm_zero] at l
  obtain ⟨i,hi,r⟩ := (e.and (l.eventually (gt_mem_nhds he))).exists
  exact (t i |>.resolve_left hi).not_ge r.le

set_option maxHeartbeats 600000 in
theorem Weak.identify (h : Weak F g v) {f : ι → ℝ → ℂ} {a : ℝ → ℂ}
    (ca : Continuous a) (cf : ∀ i, Continuous (f i))
    (e : ∀ᶠ i in F, (g i : ℝ → ℂ) =ᵐ[μp] f i)
    (u : ∀ (x : ι → ℝ) (y : ℝ), Tendsto x F (𝓝 y) → (∀ᶠ i in F, 0 ≤ x i) →
      Tendsto (fun i => f i (x i)) F (𝓝 (a y))) :
    (v : ℝ → ℂ) =ᵐ[μp] a := by
  have j (R : ℝ) (hr : 0 < R) : (∫ t in (0:ℝ)..R, v t) = ∫ t in (0:ℝ)..R, a t := by
    rw [← prim_of_nonneg _ hr.le]
    apply tendsto_nhds_unique (h.primitive hr.le)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [e,uniform_local ca u hr (show 0 < ε/(2*R) by positivity)] with i hi b
    rw [prim_congr hi,prim_of_nonneg _ hr.le,dist_eq_norm,← intervalIntegral.integral_sub
      ((cf i).intervalIntegrable _ _) (ca.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/(2*R))
      (fun x hx => b x (by rw [uIoc_of_le hr.le] at hx; exact Ioc_subset_Icc_self hx))).trans_lt ?_
    rw [sub_zero,abs_of_pos hr]; field_simp; linarith
  have vl : MemLp ((Ioi (0:ℝ)).indicator (v : ℝ → ℂ)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (L2.memLp v)
  have v' := vl.locallyIntegrable (by norm_num)
  have a' := ca.locallyIntegrable (μ := volume)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral v',
    _root_.LocallyIntegrable.ae_hasDerivAt_integral a'] with x hv ha hx
  have z := (hv 0).congr_of_eventuallyEq (f₁ := fun y => ∫ t in (0:ℝ)..y, a t) (by
    filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hx)] with y hy
    rw [← j y hy]
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall fun t ht => by
      rw [uIoc_of_le (le_of_lt hy)] at ht
      exact (indicator_of_mem ht.1 _).symm)
  rw [indicator_of_mem hx] at z
  exact z.unique (ha 0)

end Stagnation.Grow
