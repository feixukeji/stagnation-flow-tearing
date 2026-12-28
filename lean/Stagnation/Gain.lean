import Stagnation.Wave

/-! On the spectral side, the optimal uniform energy bound over wave
packets is precisely the supremum of the bounds on individual trajectories.
Both parities, the transverse Jacobian and the longitudinal stretch enter. -/
open Set MeasureTheory Filter Topology Tearing
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave
variable {P S t k d : ℝ} {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]

def PacketBound (X Y : Submodule ℂ H1) [CompleteSpace X] [CompleteSpace Y]
    (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (d : ℝ) : Prop :=
  ∀ x : ℝ → X × Y, Admissible S 0 x →
    packetEnergy S t (evolveSection P hs ht x) ≤ d*packetEnergy S 0 x

def ModeBound (X Y : Submodule ℂ H1) [CompleteSpace X] [CompleteSpace Y]
    (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (d z : ℝ) : Prop :=
  ∀ u : X × Y, Real.exp t * physicalSq S (Real.exp z) t (sectionOp X Y P hs ht z u) ≤
    d * physicalSq S (Real.exp z) 0 u

theorem mode_iff_packet (hX : H10 ≤ X) (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) :
    PacketBound X Y P hs ht d ↔ ∀ z, ModeBound X Y P hs ht d z := by
  unfold PacketBound ModeBound
  rw [packet_bound_iff hX hp hs ht]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro v
  rw [density,density,Real.exp_zero,mul_one,mul_assoc,mul_left_comm d,
    mul_le_mul_iff_right₀ (Real.exp_pos _)]

def outputSq (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (z : ℝ) (b : Blocks) :=
  physicalSq S (Real.exp z) t (sectionOp Even H10 P hs ht z b.1) +
  physicalSq S (Real.exp z) t (sectionOp H10 Even P hs ht z b.2)

def inputSq (S z : ℝ) (b : Blocks) :=
  physicalSq S (Real.exp z) 0 b.1 + physicalSq S (Real.exp z) 0 b.2

theorem output_identity (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t)
    (z : ℝ) (v : Initial S (Real.exp z)) :
    ‖evolution P S (Real.exp z) t v‖^2 =
      2 * outputSq P hs ht z (toBlocks (κ_pos hs (Real.exp_pos z) 0) v) := by
  obtain ⟨y,a,b,e⟩ := block_of_solves hs (Real.exp_pos z)
    ((wellposed hp hs (Real.exp_pos z) v).1)
  dsimp only at e
  rw [e t ht,rec_energy hs (Real.exp_pos z) ht,outputSq,
    section_spec Even H10 hp hs ht z a,section_spec H10 Even hp hs ht z b]

theorem op_iff_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (A : E →L[ℂ] F) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * ‖A‖^2 ≤ b ↔ ∀ v, a * ‖A v‖^2 ≤ b * ‖v‖^2 := by
  constructor
  · intro h v
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2)
      ha.le).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  intro h
  rw [mul_comm,← le_div_iff₀ ha,← Real.le_sqrt (norm_nonneg _) (by positivity)]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
  exact h v

theorem gain_iff_blocks (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (hd : 0 ≤ d) (z : ℝ) :
    Real.exp t * gain P S (Real.exp z) t ^ 2 ≤ d ↔
    ∀ b : Blocks, Real.exp t * outputSq P hs ht z b ≤ d * inputSq S z b := by
  rw [gain,op_iff_sq _ (Real.exp_pos _) hd]
  let a := toBlocks (κ_pos hs (Real.exp_pos z) 0)
  have e : ∀ v : Initial S (Real.exp z), ‖v‖^2 = 2 * inputSq S z (a v) :=
    initial_norm hs (Real.exp_pos z)
  have g : ∀ v : Initial S (Real.exp z), ‖evolution P S (Real.exp z) t v‖^2 =
      2 * outputSq P hs ht z (a v) := output_identity hp hs ht z
  constructor
  · intro h b
    obtain ⟨v,rfl⟩ := a.surjective b
    have f := h v
    rw [e,g] at f
    linarith
  intro h v
  rw [e,g]
  linarith [h (a v)]

theorem physicalSq_zero (S k t : ℝ) : physicalSq S k t (0 : X × Y) = 0 := by
  simp [physicalSq,total,en]

theorem gain_iff_modes (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (hd : 0 ≤ d) (z : ℝ) :
    Real.exp t * gain P S (Real.exp z) t ^ 2 ≤ d ↔
    ModeBound Even H10 P hs ht d z ∧ ModeBound H10 Even P hs ht d z := by
  rw [gain_iff_blocks hp hs ht hd]
  constructor
  · intro h
    constructor
    · intro x
      simpa only [inputSq,outputSq,map_zero,physicalSq_zero,add_zero] using h (x,0)
    intro x
    simpa only [inputSq,outputSq,map_zero,physicalSq_zero,zero_add] using h (0,x)
  rintro ⟨a,b⟩ x
  rw [inputSq,outputSq,mul_add,mul_add]
  exact add_le_add (a x.1) (b x.2)

theorem gain_iff_packets (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    (∀ k > 0, Real.exp t * gain P S k t ^ 2 ≤ d) ↔
    PacketBound Even H10 P hs ht d ∧ PacketBound H10 Even P hs ht d := by
  rw [mode_iff_packet le_top hp hs ht,mode_iff_packet le_rfl hp hs ht,← forall_and]
  constructor
  · exact fun h z => (gain_iff_modes hp hs ht hd z).mp (h _ (Real.exp_pos _))
  intro h k hk
  simpa only [Real.exp_log hk] using (gain_iff_modes hp hs ht hd (Real.log k)).mpr (h _)
end Stagnation.Wave
