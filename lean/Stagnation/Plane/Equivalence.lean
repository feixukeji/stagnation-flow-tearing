import Stagnation.Plane.Unique

/-! Equivalence of the Eulerian and Fourier Cauchy problems. -/
open Set Filter Topology MeasureTheory
open Stagnation.Slices
noncomputable section
namespace Stagnation
variable {P S : ℝ} {u : Data} {v : ℝ → Data}

theorem fourier_of_solves (hp : 0 ≤ P) (hs : 0 < S)
    (h : Solves P S u v) : FourierSolves P hs u v := by
  have y := physical_solution hp hs u
  have e : ∀ t ≥ 0, v t = propagator hp hs t u :=
    fun _ ht => Cartesian.unique hp hs h (solves_of_fourier y) ht
  obtain ⟨_,_,w,p,q⟩ := y
  refine ⟨h.1,h.2.1,w,p,fun t ht => ?_⟩
  rw [e t ht]; exact q t ht

theorem solves_iff_fourier (hp : 0 ≤ P) (hs : 0 < S) :
    Solves P S u v ↔ FourierSolves P hs u v :=
  ⟨fourier_of_solves hp hs,solves_of_fourier⟩

theorem linear_evolves (hp : 0 ≤ P) (hs : 0 < S) : Evolves P S (linear P S) := by
  intro u
  have h := solves_of_fourier ((plane_evolves hp hs u).1)
  exact ⟨h,fun _ d _ ht => Cartesian.unique hp hs d h ht⟩

theorem evolution_eq_linear (hp : 0 ≤ P) (hs : 0 < S) {t : ℝ} (ht : 0 ≤ t) :
    evolution P S t = linear P S t := by
  apply ContinuousLinearMap.ext
  intro x
  exact (linear_evolves hp hs x).2 _ ((evolution_spec ⟨_,linear_evolves hp hs⟩ x).1) t ht

end Stagnation
