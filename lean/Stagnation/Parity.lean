import Stagnation.HeatWeak

/-! Unconditional energy-class well-posedness of the two half-line problems
in transported coordinates, in differential as well as mild form. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation.Comoving

variable (X Y : Submodule ℂ H1) [CompleteSpace X] [CompleteSpace Y]

/-- H⁻¹ equations, represented in H¹ by applying the inverse reference
Laplacian to each side. Time is τ. Physical time t corresponds to clock t. -/
def Differential (P S k : ℝ) (x : X × Y) (y : ℝ → X × Y) : Prop :=
  y 0 = x ∧ ContinuousOn y (Ici 0) ∧
  ∀ t > 0,
    HasDerivAt (fun u => mass X (y u).1)
      (mass X (aPart X Y S k t (y t)) - (y t).1) t ∧
    HasDerivAt (fun u => mass Y (y u).2)
      (mass Y (gPart X Y P S k t (y t)) - P • (y t).2) t

def WellPosed (P S k : ℝ) : Prop :=
  ∃ E : ℝ → (X × Y) →L[ℂ] (X × Y),
    (∀ x, Differential X Y P S k x (fun t => E t x)) ∧
    (∀ x y, Differential X Y P S k x y → ∀ t ≥ 0, y t = E t x) ∧
    ∀ T ≥ 0, BddAbove ((fun t => ‖E t‖) '' Icc 0 T)

variable {P S k : ℝ}

set_option maxHeartbeats 1000000 in
theorem forced_components {f : ℝ → X × Y} (hf : Continuous f) (x : X × Y)
    (t : ℝ) :
    (diagonal X Y P).E t x + (∫ s in (0:ℝ)..t, (diagonal X Y P).E (t-s) (f s)) =
      (forced X 1 x.1 (fun t => (f t).1) t,forced Y P x.2 (fun t => (f t).2) t) := by
  have h : Continuous (fun s => (diagonal X Y P).E (t-s) (f s)) :=
    (diagonal X Y P).joint.comp (((continuous_const (y := t)).sub (continuous_id (X := ℝ))).prodMk hf)
  have i := h.intervalIntegrable 0 t (μ := volume)
  apply Prod.ext
  · exact congrArg ((heat X 1).E t x.1 + ·)
      ((ContinuousLinearMap.fst ℂ X Y).intervalIntegral_comp_comm i).symm
  exact congrArg ((heat Y P).E t x.2 + ·)
    ((ContinuousLinearMap.snd ℂ X Y).intervalIntegral_comp_comm i).symm

set_option maxHeartbeats 700000 in
theorem differential_iff_mild (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k)
    (x : X × Y) (y : ℝ → X × Y) :
    Differential X Y P S k x y ↔ Mild X Y P S k x y := by
  unfold Differential Mild Propagator.Mild
  refine and_congr_right fun h0 => and_congr_right fun c => ?_
  let L := perturb X Y P S k
  let f := fun t => L t (y (max t 0))
  have cf : Continuous f := (perturb_cont X Y P hs hk).clm_apply
    (c.comp_continuous (continuous_id.max continuous_const) fun x => mem_Ici.mpr (le_max_right x 0))
  have fe : ∀ t ≥ 0, f t = L t (y t) := fun t h => by simp [f,max_eq_left h]
  have a := forced_iff X one_pos.le x.1 cf.fst (y := fun t => (y t).1)
    c.fst (congrArg Prod.fst h0)
  have b := forced_iff Y hp x.2 cf.snd (y := fun t => (y t).2)
    c.snd (congrArg Prod.snd h0)
  have r : ∀ t ≥ 0, (diagonal X Y P).E t x +
      (∫ s in (0:ℝ)..t, (diagonal X Y P).E (t-s) (L s (y s))) =
      (forced X 1 x.1 (fun t => (f t).1) t,forced Y P x.2 (fun t => (f t).2) t) := by
    intro t ht
    rw [← forced_components X Y cf x t]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht] at hu
    simp only [fe _ hu.1]
  constructor
  · intro h t ht
    have u := a.mp (by
      intro s h'
      simp only [fe _ h'.le,one_smul]
      exact (h s h').1) t ht
    have v := b.mp (by
      intro s h'
      simp only [fe _ h'.le]
      exact (h s h').2) t ht
    exact (Prod.ext u v).trans (r t ht).symm
  intro h t ht
  have e := fun s hs => (h s hs).trans (r s hs)
  have u := a.mpr (fun s hs => congrArg Prod.fst (e s hs)) t ht
  have v := b.mpr (fun s hs => congrArg Prod.snd (e s hs)) t ht
  simp only [fe _ ht.le,one_smul] at u v
  exact ⟨u,v⟩

theorem wellposed (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) : WellPosed X Y P S k := by
  obtain ⟨E,h,unique,b⟩ := exists_mild X Y hp hs hk
  exact ⟨E,fun x => (differential_iff_mild X Y hp hs hk x _).mpr (h x),
    fun x y d => unique x y ((differential_iff_mild X Y hp hs hk x y).mp d),b⟩

/-- Tearing (even flux), then the other parity. -/
theorem both_parities (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k) :
    WellPosed ⊤ H10 P S k ∧ WellPosed H10 ⊤ P S k :=
  ⟨wellposed ⊤ H10 hp hs hk, wellposed H10 ⊤ hp hs hk⟩

end Stagnation.Comoving
