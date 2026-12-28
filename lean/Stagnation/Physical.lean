import Stagnation.Orthogonal

/-! Reconstruction on real solenoidal pairs. This operator has the exact
Plancherel norm and solves the Fourier Cauchy problem. Its identification
with the Eulerian weak problem on the plane requires the PDE argument. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Wave
noncomputable section
namespace Stagnation.Slices
instance complete_sol : CompleteSpace sol :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

variable {P S t : ℝ}

def initial (hs : 0 < S) : Data →L[ℝ] bundle S :=
  ((transform hs 0).toContinuousLinearMap.comp includeData).codRestrict
    ((bundle S).restrictScalars ℝ) (initial_mem hs)

theorem initial_surj (hs : 0 < S) : Function.Surjective (initial hs) := by
  intro v
  obtain ⟨u,h⟩ := initial_onto hs v
  exact ⟨u,Subtype.ext h⟩

def project : Raw →L[ℝ] Data :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ sol sol).symm.toContinuousLinearMap.comp
    ((sol.orthogonalProjectionOnto.prodMap sol.orthogonalProjectionOnto).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Field Field).toContinuousLinearMap)

theorem project_include (v : Data) : project (includeData v) = v := by
  change WithLp.toLp 2 (sol.orthogonalProjectionOnto v.fst.val,
    sol.orthogonalProjectionOnto v.snd.val) = v
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

theorem include_project {u : Raw} (hu : Free u) : includeData (project u) = u := by
  obtain ⟨v,rfl⟩ := (free_range _).mp hu
  rw [project_include]

def propagator (hp : 0 ≤ P) (hs : 0 < S) (t : ℝ) : Operator :=
  project.comp ((transform hs t).symm.toContinuousLinearMap.comp
    (((flow hp hs t).restrictScalars ℝ).comp (initial hs)))

theorem propagator_eq (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (v : Data) :
    transform hs t (includeData (propagator hp hs t v)) = direct hp hs ht (initial hs v) := by
  let u := (transform hs t).symm (direct hp hs ht (initial hs v))
  have a : Free u := by
    rw [free_iff hs t]
    unfold u
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact direct_sol hp hs ht _
  change transform hs t (includeData (project
    ((transform hs t).symm (flow hp hs t (initial hs v))))) = _
  rw [flow_pos hp hs ht,include_project a,ContinuousLinearEquiv.apply_symm_apply]

theorem propagator_init (hp : 0 ≤ P) (hs : 0 < S) (u : Data) :
    propagator hp hs 0 u = u := by
  apply include_injective
  apply (transform hs 0).injective
  rw [propagator_eq hp hs le_rfl,direct_init]; rfl

def factor (S : ℝ) := 2 * (δ S * length 0)

theorem factor_pos (hs : 0 < S) : 0 < factor S :=
  mul_pos (by norm_num) (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs)) (length_pos _))

theorem initial_sq (hs : 0 < S) (u : Data) :
    ‖u‖^2 = factor S * ‖initial hs u‖^2 := plancherel_data hs 0 u

theorem terminal_sq (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (u : Data) :
    ‖propagator hp hs t u‖^2 =
      factor S * (Real.exp t * ‖direct hp hs ht (initial hs u)‖^2) := by
  rw [plancherel_data hs t,propagator_eq hp hs ht,factor,length,length,Real.exp_zero]
  ring

theorem norm_criterion (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) {d : ℝ} (hd : 0 ≤ d) :
    ‖propagator hp hs t‖^2 ≤ d ↔ Real.exp t * ‖direct hp hs ht‖^2 ≤ d := by
  rw [op_iff_sq _ (Real.exp_pos _) hd]
  constructor
  · intro h v
    obtain ⟨u,rfl⟩ := initial_surj hs v
    have a := pow_le_pow_left₀ (norm_nonneg _) ((propagator hp hs t).le_opNorm u) 2
    rw [mul_pow,terminal_sq hp hs ht,initial_sq hs u] at a
    apply le_of_mul_le_mul_left _ (factor_pos hs)
    exact a.trans ((mul_le_mul_of_nonneg_right h
      (mul_nonneg (factor_pos hs).le (sq_nonneg _))).trans_eq (by ring))
  intro h
  rw [← Real.le_sqrt (norm_nonneg _) hd]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [terminal_sq hp hs ht,mul_pow,Real.sq_sqrt hd,initial_sq hs u]
  exact (mul_le_mul_of_nonneg_left (h (initial hs u)) (factor_pos hs).le).trans_eq (by ring)

theorem norm_exact (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) :
    ‖propagator hp hs t‖ = Real.exp (t/2) * sSup ((fun k => gain P S k t) '' Ioi 0) := by
  rw [← direct_norm hp hs ht]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have a := (norm_criterion hp hs ht (sq_nonneg _)).mp le_rfl
  have b := (norm_criterion hp hs ht (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).mpr le_rfl
  rw [mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(t/2) = t by push_cast; ring]
  exact le_antisymm b a

theorem norm_by_packets (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) {d : ℝ} (hd : 0 ≤ d) :
    ‖propagator hp hs t‖^2 ≤ d ↔
      PacketBound Even H10 P hs ht d ∧ PacketBound H10 Even P hs ht d := by
  rw [norm_criterion hp hs ht hd,← gain_iff_packets hp hs ht hd]
  constructor
  · intro h k hk
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (gain_le_direct hp hs ht hk) 2) (Real.exp_pos _).le) h
  intro h
  rw [mul_comm,← le_div_iff₀ (Real.exp_pos _),← Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine direct_le_of_gain hp hs ht (by positivity) (fun k hk => Real.le_sqrt_of_sq_le ?_)
  rw [le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact h k hk

end Stagnation.Slices
