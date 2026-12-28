import Stagnation.Magnetic

/-! Existence of genuine solutions of the Eulerian wave equations on the
full line, including the time derivative of L and the initial right derivative. -/
open Tearing Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

variable {P S k t : ℝ} {φ : ℝ → ℂ} {z : Blocks} {y : ℝ → H1R × H1R}

theorem Good.mem {φ : ℝ → ℂ} (p : Good φ) : MemLp φ 2 volume :=
  p.1.continuous.memLp_of_hasCompactSupport p.2

theorem test_diff {φ ψ : ℝ → ℂ} (p : Good φ) (q : Good ψ) (u : H1R) (t : ℝ) :
    test (pulled t u) (φ-ψ) = test (pulled t u) φ - test (pulled t u) ψ := by
  have m : MemLp (pulled t u) 2 volume := dilate_mem (Real.exp_pos t) (H1R.toL u)
  unfold test
  simp only [Pi.sub_apply,mul_sub]
  exact integral_sub (m.integrable_mul p.mem) (m.integrable_mul q.mem)

def magPot (y : ℝ → H1R × H1R) (t : ℝ) := pulled t (moving y t).1
def velPot (y : ℝ → H1R × H1R) (t : ℝ) := pulled t (moving y t).2

theorem Material.induction (h : Material P S k z y) (hs : 0 < S) (hk : 0 < k)
    (p : Good φ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => test (magPot y s) φ)
      (test (magPot y t) (transport φ - L (κ S k t) φ) +
        K k t * test (velPot y t) (mulF φ)) (Ici 0) t := by
  simp only [magPot,velPot,test_diff p.adv (p.lap _),test_lap S k ht _ p,test_ip _ _ p.adv,
    test_mag ht _ p,test_ip _ _ p]
  exact (h.moving_flux hs hk p ht).congr_deriv (by ring)

theorem Material.vorticity (h : Material P S k z y) (hs : 0 < S) (hk : 0 < k)
    (p : Good φ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => test (velPot y s) (L (κ S k s) φ))
      (test (velPot y t) (L (κ S k t) (transport φ)) -
       K k t * test (magPot y t) (force (κ S k t) φ) -
       P * test (velPot y t) (L (κ S k t) (L (κ S k t) φ))) (Ici 0) t := by
  have a := h.moving_momentum hs hk p (dual_cont S k t p) (fun s _ => dual_eq S k t p s) ht
  refine (a.congr_of_eventuallyEq ?_ ?_).congr_deriv ?_
  · filter_upwards [self_mem_nhdsWithin] with s h using test_lap S k h _ p
  · exact test_lap S k ht _ p
  rw [velPot,magPot,test_lap S k ht _ p.adv,test_lap S k ht _ (p.lap _),
    ← stress_value S k ht p,← physicalLap_dual S k p ht]
  ring

theorem from_material (hs : 0 < S) (hk : 0 < k) (h : Material P S k z y)
    {U : ℝ → State} (e : ∀ t ≥ 0, U t = reconstruct hs hk t (blockPair (moving y t)))
    (ht : 0 ≤ t) : a S k t (U t) =ᵐ[volume] magPot y t ∧
      g S k t (U t) =ᵐ[volume] velPot y t := by
  rw [e t ht]
  have b := a_recovered hs hk t (blockPair (moving y t))
  have c := g_recovered hs hk t (blockPair (moving y t))
  rw [ContinuousLinearEquiv.symm_apply_apply] at b c
  exact ⟨b,c⟩

set_option maxHeartbeats 700000 in
theorem solves_of_block (hs : 0 < S) (hk : 0 < k) {v : Initial S k} {U : ℝ → State}
    (h : BlockSolution P hs hk v U) : Solves P S k v U := by
  have i : U 0 = embed v := by
    obtain ⟨y,a,b,e⟩ := h
    have z : y 0 = toBlocks (κ_pos hs hk 0) v := Prod.ext a.1 b.1
    rw [e 0 le_rfl,show clock 0 = 0 by simp [clock],z,rec_init]
  refine ⟨i,block_cont hs hk h,?_⟩
  obtain ⟨y,m,e⟩ := block_cases hs hk h
  intro t ht
  have j := rec_sol hs hk t (blockPair (moving y t))
  rw [← e t ht] at j
  refine ⟨j.1,j.2,?_⟩
  intro φ c b
  have p : Good φ := ⟨c,b⟩
  have u := fun s h => from_material hs hk m e (t := s) h
  have f := test_congr (u t ht).1
  have d := test_congr (u t ht).2
  constructor
  · rw [f,d]
    refine (m.induction hs hk p ht).congr_of_eventuallyEq ?_ (f φ)
    filter_upwards [self_mem_nhdsWithin] with s h using test_congr (u s h).1 φ
  rw [f,d,d]
  refine (m.vorticity hs hk p ht).congr_of_eventuallyEq ?_ (d _)
  filter_upwards [self_mem_nhdsWithin] with s h using test_congr (u s h).2 _

theorem wave_existence (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) :
    ∃ E : ℝ → Initial S k →L[ℂ] State, (∀ v, Solves P S k v (fun t => E t v)) ∧
      (∀ v, BlockSolution P hs hk v (fun t => E t v)) ∧
      ∀ t ≥ 0, ‖E t‖ ≤ √(Real.exp (t + 2*crude S*clock t)) := by
  obtain ⟨E,h,-,-,-,b⟩ := block_wellposed hp hs hk
  exact ⟨E,fun v => solves_of_block hs hk (h v),h,b⟩

end Stagnation.Wave
