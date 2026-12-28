import Stagnation.Split
import Stagnation.Packets
import Stagnation.Stretch

/-! Reconstruction of the two physical L² fields at each frequency from
the two half-line Cauchy problems. The evolution is characterized here by
the transformed equations. The Eulerian test-function characterization
in Wave.Solves is a separate assertion. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave
variable {S k P t : ℝ}

def forget (b : ℝ) : Pair b →L[ℂ] State :=
  LinearMap.mkContinuous
    { toFun := asFields b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by
      rw [one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      change ‖asFields b u‖^2 ≤ _
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      exact le_rfl)

def fields {b : ℝ} (hb : 0 < b) : (H1R × H1R) →L[ℂ] State :=
  (forget b).comp (potentialPair hb).toContinuousLinearMap

theorem fields_sq {b : ℝ} (hb : 0 < b) (u : H1R × H1R) :
    ‖fields hb u‖^2 = ‖curl b u.2‖^2 + ‖curl b u.1‖^2 := by
  change ‖asFields b (potentialPair hb u)‖^2 = _
  rw [potentials,WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (‖curl b u.2‖^2 + ·) (curl_phase b u.1)

theorem fields_block {b : ℝ} (hb : 0 < b) (z : Blocks) :
    ‖fields hb (blockPair.symm z)‖^2 = 2 * blockSq b z := by
  let v := potentialPair hb (blockPair.symm z)
  have e := physical_norm hb v
  have g : toBlocks hb v = z := by
    rw [toBlocks,ContinuousLinearEquiv.trans_apply]
    unfold v
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [g] at e
  rw [← e,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]; rfl

def reconstruct (hs : 0 < S) (hk : 0 < k) (t : ℝ) : Blocks →L[ℂ] State :=
  let r := stretchL (Real.exp_pos t)
  (fields (κ_pos hs hk t)).comp ((r.prodMap r).comp blockPair.symm.toContinuousLinearMap)

theorem rec_init (hs : 0 < S) (hk : 0 < k) (v : Initial S k) :
    reconstruct hs hk 0 (toBlocks (κ_pos hs hk 0) v) = embed v := by
  have a : ∀ w, stretchL (Real.exp_pos 0) w = w := by
    intro w
    have z : ∀ x : ℝ, ∀ h : 0 < x, x = 1 → stretchL h w = w := by
      rintro _ _ rfl; exact stretch_one w
    exact z _ _ Real.exp_zero
  let b := κ_pos hs hk 0
  have eq : blockPair.symm (toBlocks b v) = (potentialPair b).symm v :=
    blockPair.symm_apply_apply _
  let u := blockPair.symm (toBlocks b v)
  change fields b (stretchL (Real.exp_pos 0) u.1,stretchL (Real.exp_pos 0) u.2) = _
  rw [a,a]
  change asFields _ (potentialPair b (blockPair.symm (toBlocks b v))) = _
  rw [eq,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem rec_sol (hs : 0 < S) (hk : 0 < k) (t : ℝ) (z : Blocks) :
    (reconstruct hs hk t z).fst ∈ solK (κ S k t) ∧
    (reconstruct hs hk t z).snd ∈ solK (κ S k t) :=
  ⟨curl_mem _ _,curl_mem _ _⟩

theorem rec_energy (hs : 0 < S) (hk : 0 < k) (ht : 0 ≤ t) (z : Blocks) :
    ‖reconstruct hs hk t z‖^2 =
    2*(physicalSq S k t z.1 + physicalSq S k t z.2) := by
  let u := blockPair.symm z
  let r := stretchL (Real.exp_pos t)
  let b := κ S k t / Real.exp t
  have h : 0 < b := div_pos (κ_pos hs hk _) (Real.exp_pos _)
  have e : ‖reconstruct hs hk t z‖^2 = Real.exp t * ‖fields h u‖^2 := by
    change ‖fields (κ_pos hs hk t) (r u.1,r u.2)‖^2 = _
    rw [fields_sq,fields_sq]
    simp only [r,b,stretch_curl,mul_add]
  have v : c S k (clock t) = b^2 := by rw [c_eq S k ht,Real.exp_neg, ← div_eq_mul_inv]
  rw [e,show u = blockPair.symm z from rfl,fields_block h]
  simp only [physicalSq,total,v]
  change Real.exp t * (2*blockSq b z) = 2 * (Real.exp t*(nk2 b z.1.1 + nk2 b z.1.2) +
    Real.exp t*(nk2 b z.2.1 + nk2 b z.2.2))
  unfold blockSq; ring

def BlockSolution (P : ℝ) (hs : 0 < S) (hk : 0 < k) (v : Initial S k) (U : ℝ → State) : Prop :=
  let u := toBlocks (κ_pos hs hk 0) v
  ∃ y : ℝ → Blocks,
    Differential Even H10 P S k u.1 (fun s => (y s).1) ∧
    Differential H10 Even P S k u.2 (fun s => (y s).2) ∧
    ∀ t ≥ 0, U t = reconstruct hs hk t (y (clock t))

set_option maxHeartbeats 700000 in
theorem block_bound (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) (ht : 0 ≤ t)
    {v : Initial S k} {U : ℝ → State} (h : BlockSolution P hs hk v U) :
    ‖U t‖^2 ≤ ‖v‖^2 * Real.exp (t + 2*crude S*clock t) := by
  obtain ⟨y,a,b,e⟩ := h
  rw [e t ht,rec_energy hs hk ht,initial_norm hs hk]
  rw [mul_assoc (2:ℝ),add_mul]
  have i := frequency_uniform (X := Even) (Y := H10) (y := fun s => (y s).1)
    (x := (toBlocks (κ_pos hs hk 0) v).1) le_top hp hs hk a ht
  have j := frequency_uniform (X := H10) (Y := Even) (y := fun s => (y s).2)
    (x := (toBlocks (κ_pos hs hk 0) v).2) le_rfl hp hs hk b ht
  exact mul_le_mul_of_nonneg_left (add_le_add i j) (by norm_num : (0:ℝ) ≤ 2)

set_option maxHeartbeats 1000000 in
theorem block_wellposed (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) :
    ∃ E : ℝ → Initial S k →L[ℂ] State,
      (∀ v, BlockSolution P hs hk v (fun t => E t v)) ∧
      (∀ v U, BlockSolution P hs hk v U → ∀ t ≥ 0, U t = E t v) ∧
      (∀ v, E 0 v = embed v) ∧
      (∀ t ≥ 0, ∀ v, (E t v).fst ∈ solK (κ S k t) ∧ (E t v).snd ∈ solK (κ S k t)) ∧
      ∀ t ≥ 0, ‖E t‖ ≤ √(Real.exp (t + 2*crude S*clock t)) := by
  obtain ⟨⟨A,hA,a,-⟩,⟨B,hB,b,-⟩⟩ := both_parities hp hs hk
  let L : Initial S k →L[ℂ] Blocks := (toBlocks (κ_pos hs hk 0)).toContinuousLinearMap
  let J : ℝ → Blocks →L[ℂ] Blocks := fun s => (A s).prodMap (B s)
  let E : ℝ → Initial S k →L[ℂ] State := fun t => (reconstruct hs hk t).comp ((J (clock t)).comp L)
  have e : ∀ v, BlockSolution P hs hk v (fun t => E t v) :=
    fun v => ⟨fun s => J s (L v),hA (L v).1,hB (L v).2,fun _ _ => rfl⟩
  refine ⟨E,e,?_,?_,?_,?_⟩
  · intro v U d t ht
    obtain ⟨y,ha,hb,he⟩ := d
    have z : y (clock t) = J (clock t) (L v) :=
      Prod.ext (a _ _ ha _ (clock_nonneg ht)) (b _ _ hb _ (clock_nonneg ht))
    rw [he _ ht,z]; rfl
  · intro v
    have j : J (clock 0) (L v) = L v := by
      rw [show clock 0 = 0 by simp [clock]]
      exact Prod.ext (hA (L v).1).1 (hB (L v).2).1
    exact (congrArg (reconstruct hs hk 0) j).trans (rec_init hs hk v)
  · intro t _ v
    exact rec_sol hs hk t (J (clock t) (L v))
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Real.exp_pos _).le,mul_comm]
  exact block_bound (U := fun t => E t v) (v := v) hp hs hk ht (e v)
end Stagnation.Wave
