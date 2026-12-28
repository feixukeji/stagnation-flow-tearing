import Stagnation.Grow.Flatten

/-! The two lower semicontinuity estimates in the outer form. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Grow
variable {ι : Type*} {F : Ultrafilter ι} {d k : ι → ℝ} {u : ι → H1} {C : ℝ}

theorem prim_unique {v w : L2} (h : ∀ x > 0, prim v x = prim w x) : v = w := by
  have a := H1.ae_zero_of_prim ((L2.memLp v).sub (L2.memLp w)) (fun x hx => by
    change ∫ t in (0:ℝ)..x, (v t - w t) = 0
    rw [intervalIntegral.integral_sub (L2.intInt _ le_rfl hx.le) (L2.intInt _ le_rfl hx.le),
      ← prim_of_nonneg _ hx.le,← prim_of_nonneg _ hx.le,h x hx,sub_self])
  apply Lp.ext
  filter_upwards [a] with x hx using sub_eq_zero.mp hx

theorem prim_rescaled_diff {d x : ℝ} (hd : 0 < d) (hx : 0 < x) (v w : H1)
    (h : H1.f w (d*x) = p w) :
    prim (rescale d (H1.d v - H1.d w)) x = prim (rescale d (H1.d v)) x := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne')
  rw [rescale_prim hd _ hx.le,rescale_prim hd _ hx.le,← map_sub,prim_of_nonneg _ (by positivity),
    prim_of_nonneg _ (by positivity),← H1.f_sub_eq _ le_rfl (by positivity),
    ← H1.f_sub_eq _ le_rfl (by positivity),H1.f_sub,H1.f_sub,h,p_apply]
  ring

theorem rest_lower (hc : 0 ≤ C) (hd : Tendsto d F (𝓝 0))
    (b : ∀ᶠ i in F, 0 < d i ∧ ‖p (u i)‖^2 ≤ d i^2*C ∧
      ‖H1.d (err (u i))‖^2 ≤ d i*C) {g : L2}
    (hg : Weak F (fun i => rescale (d i) (H1.d (err (u i)))) g)
    {a : ℝ} (t : Tendsto (fun i => rest (u i)/d i) F (𝓝 a)) :
    ‖g‖^2 ≤ a := by
  obtain ⟨B,hB,y⟩ := local_derivative
  let m := fun z : ℝ => 2*(z*C + √z*C)
  let h := fun z => 22*m z*√z + 2*√(m z)*√(B*(C+m z))
  have c : Continuous h := by unfold h m; fun_prop
  have l := t.add ((c.tendsto 0).comp hd)
  rw [show h 0 = 0 by simp [h,m],add_zero] at l
  have p : ∀ i, ∃ v : H1, (0 < d i ∧ ‖Grow.p (u i)‖^2 ≤ d i^2*C ∧
      ‖H1.d (err (u i))‖^2 ≤ d i*C) →
      (∀ x ∈ Icc 0 (√(d i)), H1.f v x = Grow.p v) ∧
      ‖rescale (d i) (H1.d (err (u i))-H1.d v)‖^2 ≤ rest (u i)/d i + h (d i) := by
    intro i
    by_cases z : 0 < d i ∧ ‖Grow.p (u i)‖^2 ≤ d i^2*C ∧ ‖H1.d (err (u i))‖^2 ≤ d i*C
    · obtain ⟨v,w⟩ := local_flat z.1 hc (u i) z.2.1 z.2.2 y (by linarith)
      refine ⟨v,fun _ => ⟨w.1,?_⟩⟩
      unfold h m; rw [← add_assoc]; exact w.2
    exact ⟨0,fun e => (z e).elim⟩
  choose v hv using p
  let f := fun i => rescale (d i) (H1.d (err (u i)) - H1.d (v i))
  have z : ∀ᶠ i in F, ‖f i‖^2 ≤ rest (u i)/d i + h (d i) :=
    b.mono fun i hi => (hv i hi).2
  obtain ⟨w,hw⟩ := weak_lim (z.and (l.eventually (gt_mem_nhds
    (show a < a+1 by linarith))) |>.mono fun i e => e.1.trans e.2.le)
  suffices g = w by rw [this]; exact hw.lower l z
  apply prim_unique
  intro x hx
  refine tendsto_nhds_unique (hg.primitive hx.le) ((hw.primitive hx.le).congr' ?_)
  have s := hd.mul_const (x^2)
  rw [zero_mul] at s
  filter_upwards [b,s.eventually (gt_mem_nhds one_pos)] with i hi h'
  apply prim_rescaled_diff hi.1 hx
  have dp := hi.1
  apply (hv i hi).1
  refine ⟨by positivity,Real.le_sqrt_of_sq_le ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h'.le dp.le]

theorem flux_moving (hc : 0 ≤ C) (hd : Tendsto d F (𝓝 0))
    (b : ∀ᶠ i in F, 0 < d i ∧ A (u i) = 1 ∧ ‖p (u i)‖^2 ≤ d i^2*C ∧
      ‖H1.d (err (u i))‖^2 ≤ d i*C)
    {x : ι → ℝ} {y : ℝ} (t : Tendsto x F (𝓝 y)) (h : ∀ᶠ i in F, 0 ≤ x i) :
    Tendsto (fun i => H1.f (u i) (x i)) F (𝓝 (G y : ℂ)) := by
  have e := ((hd.pow 2).mul_const C).sqrt.add
    (t.sqrt.mul (hd.mul_const C).sqrt)
  norm_num at e
  have z : Tendsto (fun i => H1.f (err (u i)) (x i)) F (𝓝 0) := by
    refine squeeze_zero_norm' ?_ e
    filter_upwards [b,h] with i hi hx
    have a := H1.f_sub_zero_le (err (u i)) hx
    have q : H1.f (err (u i)) 0 = p (u i) := by rw [← p_apply]; simp [err]
    rw [q] at a
    refine (norm_le_norm_sub_add _ (p (u i))).trans ?_
    rw [add_comm]
    exact add_le_add (Real.le_sqrt_of_sq_le hi.2.2.1) (a.trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hi.2.2.2) (Real.sqrt_nonneg _)))
  have m := z.add (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((G_cont.tendsto y).comp t))
  rw [zero_add] at m
  refine m.congr' ?_
  filter_upwards [b,h] with i hi hx
  simp only [Function.comp_apply,err,H1.f_sub,H1.f_smul,hi.2.1,one_mul,
    profile_f hx,sub_add_cancel]

theorem mass_lower (hc : 0 ≤ C) (hd : Tendsto d F (𝓝 0))
    (b : ∀ᶠ i in F, 0 < d i ∧ A (u i) = 1 ∧ ‖p (u i)‖^2 ≤ d i^2*C ∧
      ‖H1.d (err (u i))‖^2 ≤ d i*C)
    {a s : ℝ} (hm : Tendsto (fun i => k i/√(d i)) F (𝓝 s))
    (t : Tendsto (fun i => k i^2*‖H1.toL2 (u i)‖^2/d i) F (𝓝 a)) :
    J*s^2 ≤ a := by
  let v := fun i => ((k i/√(d i):ℝ):ℂ) • H1.toL2 (u i)
  have e : Tendsto (fun i => ‖v i‖^2) F (𝓝 a) := by
    refine t.congr' (b.mono fun i hi => ?_)
    dsimp only [v]
    rw [norm_mulL2,div_pow,Real.sq_sqrt hi.1.le]; ring
  obtain ⟨g,hg⟩ := weak_lim (e.eventually (gt_mem_nhds
    (show a < a+1 by linarith)) |>.mono fun i h => h.le)
  have r : g = (s:ℂ) • H1.toL2 profile := by
    have q := hg.identify (f := fun i x => ((k i/√(d i):ℝ):ℂ)*H1.f (u i) x)
      (a := fun x => (s:ℂ)*(G x:ℂ)) (continuous_const.mul (Complex.continuous_ofReal.comp G_cont))
      (fun i => continuous_const.mul (H1.f_continuous _)) (Eventually.of_forall fun i => by
        unfold v
        filter_upwards [Lp.coeFn_smul ((k i/√(d i):ℝ):ℂ) (H1.toL2 (u i)),H1.ae_eq (u i)]
          with x hx hy
        rw [hx,Pi.smul_apply,smul_eq_mul,hy])
      (fun x y tx hx => (Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul
        (flux_moving hc hd b tx hx))
    apply Lp.ext
    filter_upwards [q,Lp.coeFn_smul (s:ℂ) (H1.toL2 profile),H1.ae_eq profile,ae_μp_pos]
      with x hx hy hz h
    rw [hx,hy,Pi.smul_apply,smul_eq_mul,hz,profile_f h.le]
  have l := hg.lower e (Eventually.of_forall fun _ => le_rfl)
  rwa [r,norm_mulL2,profile_norm,mul_comm] at l

end Stagnation.Grow
