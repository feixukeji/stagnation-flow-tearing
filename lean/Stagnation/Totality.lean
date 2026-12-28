import Stagnation.Eulerian

/-! Compact tests and the images of compact tests under 1-∂² separate H¹.
For the range assertion, test against translated functions and use the
absence of bounded nonzero solutions of v''=v on the whole line. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Wave

variable {φ : ℝ → ℂ}
def tr (φ : ℝ → ℂ) (s x : ℝ) := φ (s+x)
theorem Good.shift (p : Good φ) (t : ℝ) : Good (tr φ t) :=
  ⟨p.1.comp (contDiff_const.add contDiff_id),p.2.comp_homeomorph (Homeomorph.addLeft t)⟩

theorem tr_deriv (p : Good φ) (s : ℝ) : deriv (tr φ s) = tr (deriv φ) s := by
  funext x
  have d := (p.der (s+x)).scomp x ((hasDerivAt_id' x).const_add s)
  exact d.deriv.trans (by simp [tr])

def phi (p : Good φ) (s : ℝ) := H1R.toL (probe (p.shift s) 0)
theorem phi_ae (p : Good φ) (s : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), phi p s x = conj (φ (s+x)) := by
  filter_upwards [probe_val (p.shift s) 0] with x h
  simpa [phi,pull,tr] using h

theorem phi_norm (p : Good φ) (s : ℝ) : ‖phi p s‖ = ‖phi p 0‖ := by
  have e : ∀ r, ‖phi p r‖^2 = ∫ x, ‖φ x‖^2 := by
    intro r
    rw [LL_sq,← integral_add_left_eq_self (fun x => ‖φ x‖^2) r]
    apply integral_congr_ae
    filter_upwards [phi_ae p r] with x h
    simp only [h,Complex.norm_conj]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((e s).trans (e 0).symm)

theorem phi_deriv (p : Good φ) (t : ℝ) : HasDerivAt (phi p) (phi p.dd t) t := by
  have c : ∀ {g : ℝ → ℂ}, Good g →
      Continuous (Function.uncurry (fun s x => conj (g (s+x)))) :=
    fun h => Complex.continuous_conj.comp (h.1.continuous.comp (continuous_fst.add continuous_snd))
  have b : ∀ {g : ℝ → ℂ}, Good g →
      ∃ R > 0, ∀ s ∈ Icc (t-1) (t+1), ∀ x, R ≤ |x| → conj (g (s+x)) = 0 := by
    intro g h
    obtain ⟨R,hR,k⟩ := Line.bounded_support h.2
    refine ⟨R+|t|+1,by positivity,fun s hs x hx => ?_⟩
    have f : |s| ≤ |t|+1 := abs_le.mpr
      ⟨by linarith [neg_le_abs t,hs.1], by linarith [le_abs_self t,hs.2]⟩
    have l := abs_sub (s+x) s
    rw [add_sub_cancel_left] at l
    rw [k (s+x) (by linarith), map_zero]
  obtain ⟨R,hR,e⟩ := b p
  obtain ⟨D,hD,z⟩ := b p.dd
  refine derivative_L2 (phi_ae p) (phi_ae p.dd) (c p) (c p.dd) ?_ t
    (lt_max_of_lt_left hR : 0 < max R D) (fun s hs x hx =>
      ⟨e s hs x ((le_max_left _ _).trans hx),z s hs x ((le_max_right _ _).trans hx)⟩)
  intro s x
  apply conj_deriv
  exact ((p.der (s+x)).scomp s ((hasDerivAt_id' s).add_const x)).congr_deriv (by simp)

private theorem backward {f : ℝ → ℂ} {C : ℝ} (b : ∀ t, ‖f t‖ ≤ C)
    (d : ∀ t, HasDerivAt f (f t) t) : f 0 = 0 := by
  let w := fun t => (Real.exp (-t):ℂ)*f t
  have a : ∀ t, HasDerivAt w 0 t := fun t =>
    ((hasDerivAt_id' t).fun_neg.exp.ofReal_comp.fun_mul (d t)).congr_deriv
      (by push_cast; ring)
  have h : ∀ t, w t = f 0 := by
    intro t
    have e := is_const_of_deriv_eq_zero (fun t => (a t).differentiableAt) (fun t => (a t).deriv) t 0
    simpa [w] using e
  have lim : Tendsto w atTop (𝓝 0) := by
    have tl : Tendsto (fun t => Real.exp (-t)*C) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C
    refine squeeze_zero_norm (fun t => ?_) tl
    unfold w; rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (b t) (Real.exp_pos _).le
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun t => (h t).symm)) lim

theorem bounded_ode {f g : ℝ → ℂ} {C D : ℝ} (b : ∀ s, ‖f s‖ ≤ C)
    (c : ∀ s, ‖g s‖ ≤ D) (d : ∀ s, HasDerivAt f (g s) s)
    (e : ∀ s, HasDerivAt g (f s) s) : f 0 = 0 := by
  have u : f 0 + g 0 = 0 :=
    backward (f := fun s => f s + g s) (fun s => norm_add_le_of_le (b s) (c s))
      (fun s => ((d s).fun_add (e s)).congr_deriv (add_comm _ _))
  have v : f (-0) - g (-0) = 0 :=
    backward (f := fun s => f (-s) - g (-s)) (fun s => (norm_sub_le _ _).trans
      (add_le_add (b (-s)) (c (-s)))) (fun s =>
        (((d (-s)).fun_sub (e (-s))).scomp s (hasDerivAt_id' s).fun_neg).congr_deriv
          (by simp))
  rw [neg_zero] at v
  linear_combination u/2+v/2

def separates (v : H1R) := ∀ {φ : ℝ → ℂ} (p : Good φ), ip0 (probe p 0) v = 0

theorem separates_zero {u : H1R} (h : separates u) : u = 0 := by
  apply H1R.toL_injective
  rw [map_zero]
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((LLn.memLp (H1R.toL u)).locallyIntegrable (by norm_num))
  intro g cg sg
  have a : Good (fun x => (g x:ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp cg,sg.comp_left Complex.ofReal_zero⟩
  have e := (test_ip 0 u a).trans (h a)
  simpa [test,pulled,Complex.real_smul,mul_comm] using e

theorem lap_separates {u : H1R}
    (h : ∀ {φ : ℝ → ℂ} (p : Good φ), ip0 (probe (p.lap 1) 0) u = 0) : separates u := by
  intro φ p
  let f := fun s => ⟪phi p s,H1R.toL u⟫_ℂ
  let g := fun s => ⟪phi p.dd s,H1R.toL u⟫_ℂ
  have q : ∀ {ψ : ℝ → ℂ} (a : Good ψ) (s : ℝ), ‖⟪phi a s,H1R.toL u⟫_ℂ‖ ≤
      ‖phi a 0‖*‖H1R.toL u‖ := fun a s => (norm_inner_le_norm _ _).trans_eq (by rw [phi_norm])
  have k : ∀ s, ⟪phi p.dd.dd s,H1R.toL u⟫_ℂ = f s := by
    intro s
    have e := (test_ip 0 u ((p.shift s).lap 1)).trans (h (p.shift s))
    have e' : L 1 (tr φ s) = tr φ s - tr (deriv (deriv φ)) s := by
      funext x; rw [L,tr_deriv p,tr_deriv p.dd,Pi.sub_apply]; norm_num
    rw [e',test_diff (p.shift s) (p.dd.dd.shift s),test_ip _ _ (p.shift s),
      test_ip _ _ (p.dd.dd.shift s)] at e
    exact (sub_eq_zero.mp e).symm
  have d : ∀ s, HasDerivAt f (g s) s := by
    intro s
    exact ((phi_deriv p s).inner ℂ (hasDerivAt_const s (H1R.toL u))).congr_deriv (by simp [g])
  have e : ∀ s, HasDerivAt g (f s) s := by
    intro s
    exact ((phi_deriv p.dd s).inner ℂ (hasDerivAt_const s (H1R.toL u))).congr_deriv (by simp [k])
  have a := bounded_ode (q p) (q p.dd) d e
  have z : tr φ 0 = φ := by funext x; simp [tr]
  have b : probe (p.shift 0) 0 = probe p 0 := by
    apply H1R.toL_injective
    apply Lp.ext
    filter_upwards [probe_val (p.shift 0) 0,probe_val p 0] with x a c
    rw [a,c,z]
  rw [← b]
  exact a

end Stagnation.Wave
