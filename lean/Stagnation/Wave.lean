import Stagnation.Recover
import Stagnation.GainDef

/-! Well-posedness of the Eulerian wave equations of Statement.lean.
The operator chosen there is the solution operator and has a bound
independent of the frequency on bounded time intervals. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

variable {P S k : ℝ} {v : Initial S k} {U : ℝ → State}

theorem block_of_solves (hs : 0 < S) (hk : 0 < k) (d : Solves P S k v U) :
    BlockSolution P hs hk v U := by
  obtain ⟨y,hy,e⟩ := spatial_lift hs hk d
  let w := fun s => blockPair (y (time s))
  have i : Differential Even H10 P S k (firstBlock (y 0)) (fun s => (w s).1) :=
    (tested_iff le_top hs hk).mp (first_time d hy).recover
  have j : Differential H10 Even P S k (secondBlock (y 0)) (fun s => (w s).2) :=
    (tested_iff le_rfl hs hk).mp (second_time d hy).recover
  refine ⟨w,?_,?_,fun t ht => ?_⟩
  · rw [← e]; exact i
  · rw [← e]; exact j
  rw [hy.2 _ ht]
  simp only [w,time_clock ht]

theorem solves_iff_block (hs : 0 < S) (hk : 0 < k) :
    Solves P S k v U ↔ BlockSolution P hs hk v U :=
  ⟨block_of_solves hs hk,solves_of_block hs hk⟩

theorem exists_evolves (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) :
    ∃ E, Evolves P S k E := by
  obtain ⟨E,h,a,-⟩ := block_wellposed hp hs hk
  exact ⟨E,fun v => ⟨solves_of_block hs hk (h v),
    fun U d => a v U (block_of_solves hs hk d)⟩⟩

theorem wellposed (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) :
    Evolves P S k (evolution P S k) :=
  Classical.epsilon_spec (exists_evolves hp hs hk)

theorem unique (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k)
    (d : Solves P S k v U) (t : ℝ) (ht : 0 ≤ t) : U t = evolution P S k t v :=
  (wellposed hp hs hk v).2 _ d _ ht

set_option maxHeartbeats 600000 in
theorem uniform_bound (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    gain P S k t ≤ √(Real.exp (t + 2*crude S*clock t)) := by
  unfold gain
  apply ContinuousLinearMap.opNorm_le_bound (evolution P S k t) (by positivity)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Real.exp_pos _).le,mul_comm]
  exact block_bound (v := v) (U := fun s => evolution P S k s v) hp hs hk ht (block_of_solves hs hk ((wellposed hp hs hk v).1))

theorem time_zero (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) (v : Initial S k) :
    evolution P S k 0 v = embed v := (wellposed hp hs hk v).1.1

end Stagnation.Wave
