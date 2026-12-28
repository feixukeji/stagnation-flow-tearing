import Stagnation.Grow.Restart

/-! Realization and norm conversion for a tearing trajectory. -/
open Tearing Set Filter Topology Stagnation.Comoving Stagnation.Wave
noncomputable section
namespace Stagnation.Grow
variable {P S K t : ℝ} {u : Block} {y : ℝ → Block}

theorem zero_differential (P S K : ℝ) :
    Differential H10 Wave.Even P S K 0 (fun _ => 0) := by
  refine ⟨rfl,continuousOn_const,fun t _ => ?_⟩
  simp only [Prod.fst_zero,Prod.snd_zero,map_zero,smul_zero,sub_zero]
  exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem realize (hs : 0 < S) (hk : 0 < K) (b : Differential Wave.Even H10 P S K u y) :
    ∃ v : Initial S K, ‖v‖^2 = 2*phys (All.sheet S K) (vec u) ∧
      Wave.Solves P S K v (fun t => reconstruct hs hk t (y (clock t),0)) := by
  obtain ⟨v,hv⟩ := (toBlocks (κ_pos hs hk 0)).surjective (u,0)
  refine ⟨v,?_,solves_of_block hs hk ?_⟩
  · rw [physical_norm (κ_pos hs hk 0),hv,blockSq,sheet_initial]
    simp [phys,vec,nk2]
  unfold BlockSolution
  rw [hv]
  exact ⟨fun s => (y s,0),b,zero_differential P S K,fun _ _ => rfl⟩

theorem reset_zero (U : HH) : reset (clock 0) U = U := by
  have m (a : H1) : All.back (clock 0) a = a := by
    apply H1.eq_of_f
    intro x hx
    simpa only [r_clock le_rfl,neg_zero,Real.exp_zero,one_mul] using All.back_f (clock 0) a hx.le
  exact HH.ext' (m _) (m _)

def sheetPath (y : ℝ → Block) (t : ℝ) := reset (clock t) (vec (y (clock t)))

theorem path_zero (b : Differential Wave.Even H10 P S K u y) :
    sheetPath y 0 = vec u := by
  rw [sheetPath,reset_zero,show clock 0 = 0 by simp [clock],b.1]

theorem path_norm (S K : ℝ) (ht : 0 ≤ t) (y : ℝ → Block) :
    phys (κ S K t) (sheetPath y t) = physicalSq S K t (y (clock t)) := by
  apply mul_left_cancel₀ (r_pos (clock t)).ne'
  have e : κ S K t = All.sheet S K * r (clock t) := by rw [sheet_at,r_clock ht]
  rw [e,physicalSq,← mul_assoc,show r (clock t)*Real.exp t = 1 by
    rw [r_clock ht,← Real.exp_add,neg_add_cancel,Real.exp_zero],one_mul,
    total,c_scale (k := All.sheet S K) rfl]
  let z := y (clock t)
  exact (mul_add _ _ _).trans (congrArg₂ (· + ·)
    (back_norm (clock t) (All.sheet S K) z.1) (back_norm (clock t) (All.sheet S K) z.2))

theorem track_of_block (hs : 0 < S) (hk : 0 < K)
    (b : Differential Wave.Even H10 P S K u y) : Track P S K (sheetPath y) := by
  obtain ⟨v,-,h⟩ := realize hs hk b
  have e (t : ℝ) (ht : 0 ≤ t) :
      vec (firstBlock (liftPair hs hk h t)) = sheetPath y t :=
    read_reset hs hk ht (κ_pos hs hk t) rfl (z := (y (clock t),0))
      (liftPair_eq hs hk h t ht)
  intro t ht
  obtain ⟨w,c,d,f⟩ := track_solves hs hk h t ht
  dsimp only at d
  rw [e t ht] at d
  refine ⟨w,c,d,fun s h => ?_⟩
  exact (e (t+s) (add_nonneg ht h)).symm.trans (f s h)

theorem gain_lower (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K) (ht : 0 ≤ t)
    (b : Differential Wave.Even H10 P S K u y) :
    phys (κ S K t) (sheetPath y t) ≤ gain P S K t ^2 * phys (All.sheet S K) (vec u) := by
  obtain ⟨v,hv,h⟩ := realize hs hk b
  have z := pow_le_pow_left₀ (norm_nonneg _) ((Wave.evolution P S K t).le_opNorm v) 2
  rw [← Wave.unique hp hs hk h t ht,rec_energy hs hk ht,Wave.physicalSq_zero,mul_pow,hv] at z
  rw [path_norm S K ht,gain]
  linarith

end Stagnation.Grow
