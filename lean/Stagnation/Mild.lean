import Stagnation.Transported

/-! Global mild Cauchy problems on the two parity subspaces of the
transported line. Time for the integral equation is τ = (e^(2t)-1)/2. -/
open MeasureTheory Set Filter Topology Tearing Tearing.Par
noncomputable section
namespace Stagnation.Propagator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (U : Propagator X) (L : ℝ → X →L[ℂ] X)

def Mild (x : X) (y : ℝ → X) : Prop :=
  y 0 = x ∧ ContinuousOn y (Ici 0) ∧
    ∀ t ≥ 0, y t = U.E t x + ∫ s in (0:ℝ)..t, U.E (t-s) (L s (y s))

def SolutionOperator (S : ℝ → X →L[ℂ] X) : Prop :=
  (∀ x, U.Mild L x (fun t => S t x)) ∧
  (∀ x y, U.Mild L x y → ∀ t ≥ 0, y t = S t x) ∧
  ∀ T ≥ 0, BddAbove ((fun t => ‖S t‖) '' Icc 0 T)

variable (hL : Continuous L) {T : ℝ}

def finite (hT : 0 < T) : X →L[ℂ] Cc T X := (U.wellposed hT L hL).choose

theorem finite_spec (hT : 0 < T) (x : X) (y : Cc T X) :
    U.Solves hT L x y ↔ y = U.finite L hL hT x :=
  (U.wellposed hT L hL).choose_spec x y

theorem restrict_unique (hT : 0 < T) {x : X} {y : ℝ → X}
    (c : ContinuousOn y (Icc 0 T))
    (e : ∀ t ∈ Icc 0 T, y t = U.E t x + ∫ s in (0:ℝ)..t, U.E (t-s) (L s (y s))) :
    ∀ t ∈ Icc 0 T, y t = ext hT (U.finite L hL hT x) t := by
  let v : Cc T X := ⟨fun t => y t.val,c.restrict⟩
  have ev : ∀ t ∈ Icc 0 T, ext hT v t = y t :=
    fun _ ht => ext_eq hT _ ht
  have hv : v = U.finite L hL hT x := by
    apply (U.finite_spec L hL hT _ _).mp
    intro t ht
    rw [ev _ ht,e t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [ev s ⟨hs.1,hs.2.trans ht.2⟩]
  intro t ht
  rw [← hv,ev _ ht]

theorem overlap {R : ℝ} (hR : 0 < R) (hT : 0 < T) (le : R ≤ T) (x : X) :
    ∀ t ∈ Icc 0 R, ext hT (U.finite L hL hT x) t = ext hR (U.finite L hL hR x) t :=
  U.restrict_unique L hL hR (ext_cont hT _).continuousOn
    (fun t ht => (U.finite_spec L hL hT x _).mpr rfl t ⟨ht.1,ht.2.trans le⟩)

def evolve (t : ℝ) : X →L[ℂ] X :=
  let T := max t 0 + 1
  let hp : 0 < T := add_pos_of_nonneg_of_pos (le_max_right t 0) one_pos
  (ContinuousMap.evalCLM ℂ (projIcc (0:ℝ) T hp.le t)).comp (U.finite L hL hp)

theorem local_eq (hT : 0 < T) (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    U.evolve L hL t x = ext hT (U.finite L hL hT x) t := by
  let R := max t 0 + 1
  have hr : 0 < R := add_pos_of_nonneg_of_pos (le_max_right t 0) one_pos
  change ext hr (U.finite L hL hr x) t = _
  rcases le_total T R with h|h
  · exact U.overlap L hL hT hr h x t ht
  exact (U.overlap L hL hr hT h x t ⟨ht.1,by unfold R; linarith [le_max_left t 0]⟩).symm

theorem global : U.SolutionOperator L (U.evolve L hL) := by
  refine ⟨fun x => ⟨?_,?_,?_⟩,?_,?_⟩
  · dsimp only
    rw [U.local_eq L hL one_pos x ⟨le_rfl,one_pos.le⟩]
    exact U.start _ _ ((U.finite_spec L hL one_pos x _).mpr rfl)
  · intro t ht
    have p : 0 < t+1 := add_pos_of_nonneg_of_pos ht one_pos
    apply (ext_cont p (U.finite L hL p x)).continuousWithinAt.congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show t < t+1 by linarith))] with s hs hs'
    exact U.local_eq L hL p x ⟨hs,hs'.le⟩
  · intro t ht
    have p : 0 < t+1 := by linarith
    have b : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
    dsimp only
    rw [U.local_eq L hL p x b,(U.finite_spec L hL p x _).mpr rfl t b]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp only [U.local_eq L hL p x ⟨hs.1,hs.2.trans b.2⟩]
  · intro x y hy t ht
    have p : 0 < t+1 := by linarith
    have b : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
    rw [U.local_eq L hL p x b]
    exact U.restrict_unique L hL p (hy.2.1.mono Icc_subset_Ici_self)
      (fun s hs => hy.2.2 s hs.1) _ b
  intro T ht
  have p : 0 < T+1 := by linarith
  refine ⟨‖U.finite L hL p‖,?_⟩
  rintro _ ⟨t,h,rfl⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [U.local_eq L hL p x ⟨h.1,by linarith [h.2]⟩]
  exact (ext_le _ _ _).trans ((U.finite L hL p).le_opNorm x)
end Stagnation.Propagator

namespace Stagnation.Comoving

variable (X Y : Submodule ℂ H1) [CompleteSpace X] [CompleteSpace Y]
instance full_H1_complete : CompleteSpace (⊤ : Submodule ℂ H1) :=
  (show IsClosed ((⊤ : Submodule ℂ H1) : Set H1) from isClosed_univ).completeSpace_coe

def diagonal (P : ℝ) := (heat X 1).product (heat Y P)

def Mild (P S k : ℝ) := (diagonal X Y P).Mild (perturb X Y P S k)

theorem exists_mild {P S k : ℝ} (_hP : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) :
    ∃ E : ℝ → (X × Y) →L[ℂ] (X × Y),
      (∀ x, Mild X Y P S k x (fun t => E t x)) ∧
      (∀ x y, Mild X Y P S k x y → ∀ t ≥ 0, y t = E t x) ∧
      ∀ T ≥ 0, BddAbove ((fun t => ‖E t‖) '' Icc 0 T) :=
  ⟨_,(diagonal X Y P).global (perturb X Y P S k) (perturb_cont X Y P hs hk)⟩

set_option maxHeartbeats 800000 in
theorem parity_mild {P S k : ℝ} (hP : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) :
    (∃ E, (diagonal ⊤ H10 P).SolutionOperator (perturb ⊤ H10 P S k) E) ∧
    (∃ E, (diagonal H10 ⊤ P).SolutionOperator (perturb H10 ⊤ P S k) E) :=
  ⟨exists_mild ⊤ H10 hP hs hk,exists_mild H10 ⊤ hP hs hk⟩

end Stagnation.Comoving
