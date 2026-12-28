import MathlibImports
import Stagnation.Statement

/-! Well-posedness on real L² solenoidal pairs in the Fourier formulation
of §3. Frequencies of both signs are accounted for by the real Plancherel
equivalence. No norm or growth estimates are required as hypotheses. -/
open Set Filter Topology
noncomputable section
namespace Stagnation

variable {P S t k : ℝ}

theorem local_bound {E : ℝ → Operator} {hs : 0 < S} (h : PlaneEvolution P hs E) (T : ℝ) :
    BddAbove ((fun t => ‖E t‖) '' Icc 0 T) := by
  have b : ∀ x, ∃ C, ∀ t : Icc (0:ℝ) T, ‖E t x‖ ≤ C := by
    intro x
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((h x).1.2.1.mono (show Icc (0:ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self))
    exact ⟨C,fun t => hC _ t.2⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun t : Icc (0:ℝ) T => E t) b
  exact ⟨C,forall_mem_image.mpr fun t ht => hC ⟨t,ht⟩⟩

theorem linear_eq (hp : 0 ≤ P) (hs : 0 < S) : linear P S = Slices.propagator hp hs :=
  dif_pos (And.intro hp hs)

theorem plane_evolves (hp : 0 ≤ P) (hs : 0 < S) : PlaneEvolution P hs (linear P S) := by
  rw [linear_eq hp hs]
  exact fun u => ⟨Slices.physical_solution hp hs u,fun _ h _ ht => Slices.physical_unique hp hs h ht⟩

theorem wellPosed (hp : 0 ≤ P) : WellPosed P := fun _ hs =>
  ⟨plane_evolves hp hs,fun T _ => local_bound (plane_evolves hp hs) T,
    fun _ hk => Wave.wellposed hp hs hk⟩

theorem M_exact (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) :
    M P S t = Real.exp (t/2) * sSup ((fun k => gain P S k t) '' Ioi 0) := by
  rw [M,linear_eq hp hs,Slices.norm_exact hp hs ht]

theorem M_from_gain (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (hk : 0 < k) :
    Real.exp (t/2) * gain P S k t ≤ M P S t := by
  rw [M_exact hp hs ht,← Wave.direct_norm hp hs ht]
  exact mul_le_mul_of_nonneg_left (Wave.gain_le_direct hp hs ht hk) (Real.exp_pos _).le

theorem M_le_of_gain (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) {b : ℝ}
    (h : ∀ k > 0, Real.exp (t/2) * gain P S k t ≤ b) : M P S t ≤ b := by
  rw [M_exact hp hs ht,mul_comm,← le_div_iff₀ (Real.exp_pos _)]
  refine csSup_le ⟨_,1,mem_Ioi.mpr one_pos,rfl⟩ ?_
  rintro _ ⟨k,hk,rfl⟩
  rw [le_div_iff₀ (Real.exp_pos _),mul_comm]; exact h k hk

theorem M_crude (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) :
    M P S t ≤ Real.exp (t/2)*Wave.cap S t := by
  rw [M_exact hp hs ht,← Wave.direct_norm hp hs ht]
  exact mul_le_mul_of_nonneg_left (Wave.direct_le hp hs ht) (Real.exp_pos _).le

end Stagnation
