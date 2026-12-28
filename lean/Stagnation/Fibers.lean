import Stagnation.Gain
/-! A common ambient space for the frequency-dependent Cauchy problems.
An extension off the solenoidal subspace is used only for measurability. -/
open Tearing MeasureTheory Set Filter Topology
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

variable {P S k t : ℝ}

def readPot (b : ℝ) (v : CField) : H1R :=
  H1Rsub.orthogonalProjectionOnto (WithLp.toLp 2
    ((b:ℂ)⁻¹ • coord v 0,Complex.I⁻¹ • coord v 1))

theorem read_curl (hk : 0 < k) (u : H1R) : readPot k (curl k u) = u := by
  rw [readPot,curl_fst,curl_snd,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hk.ne'),
    inv_smul_smul₀ Complex.I_ne_zero]
  exact H1Rsub.orthogonalProjectionOnto_mem_subspace_eq_self u

variable {Z : Type*} [TopologicalSpace Z]
theorem read_cont {b : Z → ℝ} {v : Z → CField}
    (p : ∀ z, 0 < b z) (cb : Continuous b) (cv : Continuous v) :
    Continuous (fun z => readPot (b z) (v z)) := by
  have a := ((Complex.continuous_ofReal.comp cb).inv₀ (fun z =>
    Complex.ofReal_ne_zero.mpr (p z).ne')).smul ((coord_continuous 0).comp cv)
  have d := (continuous_const (y := Complex.I⁻¹)).smul ((coord_continuous 1).comp cv)
  exact H1Rsub.orthogonalProjectionOnto.continuous.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ LLn LLn).symm.continuous.comp (a.prodMk d))

def readBlocks (b : ℝ) (u : State) : Blocks :=
  blockPair (phase.symm (readPot b u.snd),readPot b u.fst)

theorem read_asFields (hk : 0 < k) (x : Pair k) :
    readBlocks k (asFields k x) = toBlocks hk x := by
  obtain ⟨w,rfl⟩ := (potentialPair hk).surjective x
  rw [toBlocks,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
  change blockPair (phase.symm (readPot k (curl k (phase w.1))),readPot k (curl k w.2)) = _
  rw [read_curl hk,read_curl hk,ContinuousLinearEquiv.symm_apply_apply]

theorem readBlocks_cont {b : Z → ℝ} {v : Z → State}
    (p : ∀ z, 0 < b z) (cb : Continuous b) (cv : Continuous v) :
    Continuous (fun z => readBlocks (b z) (v z)) :=
  blockPair.continuous.comp ((phase.symm.continuous.comp (read_cont p cb
    ((WithLp.sndL 2 ℂ CField CField).continuous.comp cv))).prodMk
      (read_cont p cb ((WithLp.fstL 2 ℂ CField CField).continuous.comp cv)))

theorem rec_cont_freq (hs : 0 < S) {b : Z → ℝ} {v : Z → Blocks} (t : ℝ)
    (p : ∀ z, 0 < b z) (cb : Continuous b) (cv : Continuous v) :
    Continuous (fun z => reconstruct hs (p z) t (v z)) := by
  have h : Continuous (fun z => κ S (b z) t) := by unfold κ K; fun_prop
  have c := blockPair.symm.continuous.comp cv
  have g := curl_cont h ((stretchL (Real.exp_pos t)).continuous.comp c.snd)
  have a := curl_cont h (phase.continuous.comp ((stretchL (Real.exp_pos t)).continuous.comp c.fst))
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ CField CField).symm.continuous.comp (g.prodMk a)

def step (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (z : ℝ) (u : State) : State :=
  let a := readBlocks (κ S (Real.exp z) 0) u
  reconstruct hs (Real.exp_pos z) t
    (sectionOp Even H10 P hs ht z a.1, sectionOp H10 Even P hs ht z a.2)

theorem step_cont (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) :
    Continuous (Function.uncurry (step P hs ht)) := by
  have x : Continuous (fun p : ℝ × State => p.1) := continuous_fst
  have v : Continuous (fun p : ℝ × State => p.2) := continuous_snd
  have k : Continuous (fun p : ℝ × State => κ S (Real.exp p.1) 0) := by unfold κ K; fun_prop
  have u := readBlocks_cont (fun p : ℝ × State => κ_pos hs (Real.exp_pos p.1) 0) k v
  have i := ((section_cont Even H10 P hs ht).comp x).clm_apply u.fst
  have j := ((section_cont H10 Even P hs ht).comp x).clm_apply u.snd
  exact rec_cont_freq hs t (fun p : ℝ × State => Real.exp_pos p.1)
    (Real.continuous_exp.comp x) (i.prodMk j)

theorem step_eq (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (z : ℝ)
    (v : Initial S (Real.exp z)) :
    step P hs ht z (embed v) = evolution P S (Real.exp z) t v := by
  have e := read_asFields (κ_pos hs (Real.exp_pos z) 0) v
  change readBlocks _ (embed v) = _ at e
  obtain ⟨y,a,b,r⟩ := block_of_solves hs (Real.exp_pos z)
    ((wellposed hp hs (Real.exp_pos z) v).1)
  dsimp only at r
  simp only [step,e,section_spec Even H10 hp hs ht z a,
    section_spec H10 Even hp hs ht z b]
  exact (r t ht).symm

theorem step_log (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (hk : 0 < k)
    (v : Initial S k) :
    step P hs ht (Real.log k) (embed v) = evolution P S k t v := by
  obtain ⟨z,rfl⟩ : ∃ z, Real.exp z = k := ⟨_,Real.exp_log hk⟩
  rw [Real.log_exp]
  exact step_eq hp hs ht z v

theorem embed_norm (v : Initial S k) : ‖embed v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]; rfl

end Stagnation.Wave
