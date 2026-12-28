import Stagnation.StrongPlane

/-! The linear Cauchy problem on real solenoidal plane data in the
Fourier formulation of the paper. We use a common set of frequencies
for the wave equations, but allow the representatives of the physical
L² Fourier coefficients to change on a null set at each time. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Wave
noncomputable section
namespace Stagnation.Slices
variable {P S t : ℝ}

theorem shift_scale (hs : 0 < S) (t : ℝ) (u : Field) :
    scaleF (inv_pos.mpr (Real.sqrt_pos.mpr hs)) (length_pos t) (shift (-t) u) =
    scaleF (inv_pos.mpr (Real.sqrt_pos.mpr hs)) (length_pos 0) u := by
  have a : 0 < δ S := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  apply Lp.ext
  filter_upwards [scaleF_ae a (length_pos t) (shift (-t) u),
    scaleF_ae a (length_pos 0) u,Measure.QuasiMeasurePreserving.ae
      (scale_null a (length_pos t)) (scaleF_ae one_pos (Real.exp_pos (-t)) u)] with x e f g
  have eq : scale 1 (Real.exp (-t)) (scale (δ S) (length t) x) = scale (δ S) (length 0) x := by
    cases x
    simp [scale,length,Real.exp_neg]
    field_simp
  exact e.trans (g.trans ((congrArg u eq).trans f.symm))

theorem inverse_shift (hs : 0 < S) (t : ℝ) (w : Positive) :
    (longitudinal hs t).symm w = shift (-t) ((longitudinal hs 0).symm w) := by
  let u := (longitudinal hs 0).symm w
  have e : longitudinal hs t (shift (-t) u) = longitudinal hs 0 u :=
    congrArg positiveFT (shift_scale hs t u)
  apply (longitudinal hs t).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,e]
  exact ((longitudinal hs 0).apply_symm_apply w).symm

theorem inverse_cont (hs : 0 < S) {g : ℝ → SpectrumSpace} (cg : Continuous g) :
    Continuous (fun t => (transform hs t).symm (g t)) := by
  have a := shift_joint continuous_neg
    ((longitudinal hs 0).symm.continuous.comp (first.continuous.comp cg))
  have b := shift_joint continuous_neg
    ((longitudinal hs 0).symm.continuous.comp (second.continuous.comp cg))
  have c := (WithLp.prodContinuousLinearEquiv 2 ℝ Field Field).symm.continuous.comp (a.prodMk b)
  apply c.congr
  intro t
  symm
  change WithLp.toLp 2 ((longitudinal hs t).symm (first (g t)),
      (longitudinal hs t).symm (second (g t))) =
    WithLp.toLp 2 (shift (-t) ((longitudinal hs 0).symm (first (g t))),
      shift (-t) ((longitudinal hs 0).symm (second (g t))))
  rw [inverse_shift hs t,inverse_shift hs t]

theorem propagator_cont (hp : 0 ≤ P) (hs : 0 < S) (u : Data) :
    Continuous (fun t => propagator hp hs t u) :=
  project.continuous.comp (inverse_cont hs (flow_cont hp hs (initial hs u)))

def FourierSolves (P : ℝ) (hs : 0 < S) (u : Data) (v : ℝ → Data) : Prop :=
  v 0 = u ∧ ContinuousOn v (Ici 0) ∧ ∃ w : ℝ → ℝ → State,
    (∀ᵐ k ∂μp, ∃ x : Initial S k, embed x = (initial hs u).val k ∧
      Wave.Solves P S k x (w k)) ∧
    ∀ t ≥ 0, ∀ᵐ k ∂μp, w k t = transform hs t (includeData (v t)) k

set_option maxHeartbeats 600000 in
theorem physical_solution (hp : 0 ≤ P) (hs : 0 < S) (u : Data) :
    FourierSolves P hs u (fun t => propagator hp hs t u) := by
  let w := fun k t => act P hs (le_max_right t 0) (initial hs u) k
  refine ⟨propagator_init hp hs u,(propagator_cont hp hs u).continuousOn,w,?_,?_⟩
  · filter_upwards [act_ae hp hs (initial hs u),ae_μp_pos] with k a hk
    obtain ⟨x,hx,e⟩ := a
    have eq : ∀ t ≥ 0, w k t = Wave.evolution P S k t x := by
      intro t ht
      exact (e _ _).trans (by rw [max_eq_left ht])
    have d := (Wave.wellposed hp hs hk x).1
    refine ⟨x,hx,?_,d.2.1.congr (fun t h => eq t h),?_⟩
    · rw [eq 0 le_rfl]; exact d.1
    intro t ht
    obtain ⟨a,b,c⟩ := d.2.2 t ht
    refine ⟨by rw [eq t ht]; exact a,by rw [eq t ht]; exact b,fun φ h s => ?_⟩
    obtain ⟨p,q⟩ := c φ h s
    rw [eq t ht]
    constructor
    · refine p.congr_of_eventuallyEq ?_ (by dsimp; rw [eq t ht])
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [eq z hz]
    refine q.congr_of_eventuallyEq ?_ (by dsimp; rw [eq t ht])
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [eq z hz]
  intro t ht
  dsimp only
  rw [propagator_eq hp hs ht]
  have e : ∀ r : ℝ, ∀ h : 0 ≤ r, r=t → act P hs h (initial hs u) = act P hs ht (initial hs u) := by
    rintro _ _ rfl; rfl
  filter_upwards [output_ae hp hs ht (initial hs u)] with k a
  exact (congrFun (e _ (le_max_right t 0) (max_eq_left ht)) k).trans a.symm

theorem physical_unique (hp : 0 ≤ P) (hs : 0 < S) {u : Data} {v : ℝ → Data}
    (h : FourierSolves P hs u v) (ht : 0 ≤ t) : v t = propagator hp hs t u := by
  obtain ⟨_,_,w,a,b⟩ := h
  apply include_injective
  apply (transform hs t).injective
  rw [propagator_eq hp hs ht]
  apply Lp.ext
  filter_upwards [a,b t ht,ae_μp_pos,output_ae hp hs ht (initial hs u)] with k e m hk p
  obtain ⟨x,hx,d⟩ := e
  have g : act P hs ht (initial hs u) k = Wave.evolution P S k t x := by
    rw [act,← hx,step_log hp hs ht hk]
  exact m.symm.trans ((unique hp hs hk d t ht).trans (p.trans g).symm)

theorem fourier_wellposed (hp : 0 ≤ P) (hs : 0 < S) :
    ∃ E : ℝ → Operator,
      (∀ u : Data, FourierSolves P hs u (fun t => E t u)) ∧
      (∀ u v, FourierSolves P hs u v → ∀ t ≥ 0, v t = E t u) ∧
      (∀ t ≥ 0, ‖E t‖ = Real.exp (t/2) * sSup ((fun k => gain P S k t) '' Ioi 0)) :=
  ⟨propagator hp hs, physical_solution hp hs, fun _ _ h _ ht => physical_unique hp hs h ht,
    fun _ ht => norm_exact hp hs ht⟩
end Stagnation.Slices
