import Stagnation.Fibers

/-! The direct integral on the positive frequency half-line, using the
initial longitudinal Fourier variable and the sheet-normal coordinate x. -/
open Set Filter Topology Tearing MeasureTheory
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

abbrev SpectrumSpace := Lp State 2 μp

def bundle (S : ℝ) : Submodule ℂ SpectrumSpace where
  carrier := {u | ∀ᵐ k ∂μp, ∃ v : Initial S k, embed v = u k}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero State 2 μp] with k a
    exact ⟨0,a.symm⟩
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu,hv,Lp.coeFn_add u v] with k a b e
    obtain ⟨x,hx⟩ := a; obtain ⟨y,hy⟩ := b
    exact ⟨x+y,by rw [e,Pi.add_apply,← hx,← hy]; rfl⟩
  smul_mem' := by
    intro z u hu
    filter_upwards [hu,Lp.coeFn_smul z u] with k a e
    obtain ⟨x,hx⟩ := a
    exact ⟨z • x,by rw [e,Pi.smul_apply,← hx]; rfl⟩

variable {P S t k : ℝ}

theorem fiberwise (u : bundle S) :
    ∀ᵐ k ∂μp, ∃ v : Initial S k, embed v = (u.val k) := u.2

def act (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (u : bundle S) (k : ℝ) : State :=
  step P hs ht (Real.log k) (u.val k)

theorem act_ae (hp : 0 ≤ P) (hs : 0 < S) (u : bundle S) :
    ∀ᵐ k ∂μp, ∃ v : Initial S k, embed v = u.val k ∧
      ∀ t : ℝ, ∀ ht : 0 ≤ t, act P hs ht u k = evolution P S k t v := by
  filter_upwards [fiberwise u,ae_μp_pos] with k e hk
  obtain ⟨v,hv⟩ := e
  refine ⟨v,hv,fun t ht => ?_⟩
  rw [act,← hv,step_log hp hs ht hk]

def cap (S t : ℝ) := √(Real.exp (t+2*crude S*clock t))
theorem cap_pos (S t : ℝ) : 0 < cap S t := Real.sqrt_pos.mpr (Real.exp_pos _)

theorem cap_mono (S : ℝ) : Monotone (cap S) := by
  intro t v h
  have p := crude_pos S
  unfold cap clock
  gcongr

theorem act_bound (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (u : bundle S) :
    ∀ᵐ k ∂μp, ‖act P hs ht u k‖ ≤ cap S t * ‖u.val k‖ := by
  filter_upwards [act_ae hp hs u,ae_μp_pos] with k e hk
  obtain ⟨v,hv,h⟩ := e
  rw [h t ht,← hv,embed_norm]
  exact (evolution P S k t).le_of_opNorm_le (uniform_bound hp hs hk ht) v

theorem act_meas (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (u : bundle S) :
    AEStronglyMeasurable (act P hs ht u) μp := by
  have m : AEStronglyMeasurable Real.log μp := Real.measurable_log.aestronglyMeasurable
  have h := (step_cont P hs ht).comp_aestronglyMeasurable (m.prodMk (Lp.aestronglyMeasurable u.val))
  exact h

theorem act_mem (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (u : bundle S) :
    MemLp (act P hs ht u) 2 μp :=
  MemLp.of_le_mul (Lp.memLp u.val) (act_meas P hs ht u) (act_bound hp hs ht u)

def output (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (u : bundle S) : SpectrumSpace :=
  (act_mem hp hs ht u).toLp _

theorem output_ae (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (u : bundle S) :
    (output hp hs ht u : ℝ → State) =ᵐ[μp] act P hs ht u :=
  (act_mem hp hs ht u).coeFn_toLp

theorem output_le (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (u : bundle S) :
    ‖output hp hs ht u‖ ≤ cap S t * ‖u‖ := by
  change _ ≤ _ * ‖u.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [output_ae hp hs ht u,act_bound hp hs ht u] with k e h
  rwa [e]

def direct (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) : bundle S →L[ℂ] SpectrumSpace :=
  LinearMap.mkContinuous
    { toFun := output hp hs ht
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [output_ae hp hs ht (u+v),output_ae hp hs ht u,output_ae hp hs ht v,
          Lp.coeFn_add (output hp hs ht u) (output hp hs ht v),Lp.coeFn_add u.val v.val,
          fiberwise u,fiberwise v,ae_μp_pos] with k a b d e m p q hk
        obtain ⟨x,hx⟩ := p; obtain ⟨y,hy⟩ := q
        rw [a,e,Pi.add_apply,b,d]
        change step P hs ht _ ((u.val+v.val : SpectrumSpace) k) =
          step P hs ht _ (u.val k) + step P hs ht _ (v.val k)
        rw [m,Pi.add_apply,← hx,← hy,show embed x + embed y = embed (x+y) by rfl,
          step_log hp hs ht hk,step_log hp hs ht hk,step_log hp hs ht hk,map_add]
      map_smul' := by
        intro z u
        change output hp hs ht (z • u) = z • output hp hs ht u
        apply Lp.ext
        filter_upwards [output_ae hp hs ht (z • u),output_ae hp hs ht u,
          Lp.coeFn_smul z (output hp hs ht u),Lp.coeFn_smul z u.val,
          fiberwise u,ae_μp_pos] with k a b d e p hk
        obtain ⟨x,hx⟩ := p
        rw [a,d,Pi.smul_apply,b]
        change step P hs ht _ ((z • u.val : SpectrumSpace) k) = z • step P hs ht _ (u.val k)
        rw [e,Pi.smul_apply,← hx,show z • embed x = embed (z • x) by rfl,
          step_log hp hs ht hk,step_log hp hs ht hk,map_smul] }
    (cap S t) (output_le hp hs ht)

theorem direct_ae (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (u : bundle S) :
    ∀ᵐ k ∂μp, ∃ v : Initial S k, embed v = u.val k ∧
      direct hp hs ht u k = evolution P S k t v := by
  filter_upwards [output_ae hp hs ht u,act_ae hp hs u] with k e a
  obtain ⟨v,hv,f⟩ := a
  exact ⟨v,hv,e.trans (f _ ht)⟩

theorem direct_init (hp : 0 ≤ P) (hs : 0 < S) (u : bundle S) :
    direct hp hs le_rfl u = u.val := by
  apply Lp.ext
  filter_upwards [direct_ae hp hs le_rfl u,ae_μp_pos] with k e hk
  obtain ⟨v,a,b⟩ := e
  rw [b,time_zero hp hs hk,a]

theorem direct_sol (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (u : bundle S) :
    ∀ᵐ k ∂μp, (direct hp hs ht u k).fst ∈ solK (κ S k t) ∧
      (direct hp hs ht u k).snd ∈ solK (κ S k t) := by
  filter_upwards [direct_ae hp hs ht u,ae_μp_pos] with k e hk
  obtain ⟨v,-,b⟩ := e
  rw [b]
  have a := (wellposed hp hs hk v).1.2.2 t ht
  exact ⟨a.1,a.2.1⟩

theorem direct_le (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) :
    ‖direct hp hs ht‖ ≤ cap S t :=
  ContinuousLinearMap.opNorm_le_bound _ (cap_pos _ _).le (output_le hp hs ht)
end Stagnation.Wave
