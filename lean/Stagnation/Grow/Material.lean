import Stagnation.Grow.Slab

/-! Write the material solution as an energy-space solution for the
fixed graph with a bounded, time-dependent forcing. -/
open Tearing Set Filter Topology MeasureTheory
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
local notation "⟪" x ", " y "⟫" => inner ℂ x y

abbrev Block := Wave.Even × H10
def up (a : H1) : Wave.Even := ⟨a,Submodule.mem_top⟩
def vec (u : Block) := HH.mk u.1 u.2
def block (U : HH) : Block := (up (HH.p1 U),HH.p2 U)
@[simp] theorem vec_block (U : HH) : vec (block U) = U := rfl
@[simp] theorem block_vec (x : Block) : block (vec x) = x := rfl

def vecL : Block →L[ℂ] HH :=
  LinearMap.mkContinuous { toFun := vec, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    2 fun u => by
      apply le_of_sq_le_sq _ (by positivity)
      change ‖vec u‖^2 ≤ _
      rw [HH.norm_sq]
      change ‖u.1‖^2+‖u.2‖^2 ≤ _
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le u) 2,
        pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le u) 2,sq_nonneg ‖u‖]

def topL : H1 →L[ℂ] Wave.Even :=
  (ContinuousLinearMap.id ℂ H1).codRestrict Wave.Even (fun _ => Submodule.mem_top)

def freeA (k d : ℝ) : HH →L[ℂ] H1 :=
  ((1-k^2:ℝ):ℂ) • HH.p1 + (mH V All.Vx).comp HH.p1 + (fieldMap d).comp HH.p2
def freeG (P k d : ℝ) : HH →L[ℂ] H10 :=
  ((P*(1-k^2):ℝ):ℂ) • HH.p2 + (drive k d).comp HH.p1

def freeze (P k d : ℝ) : Block →L[ℂ] Block :=
  ((topL.comp (freeA k d)).prod (freeG P k d)).comp vecL

theorem freeA_eq (k d : ℝ) (U : HH) :
    freeA k d U = ((1-k^2:ℝ):ℂ) • HH.p1 U + mulH V_smooth (HH.p1 U) +
      fieldMap d (HH.p2 U) := by
  simp only [freeA,add_apply,smul_apply,ContinuousLinearMap.comp_apply,mH_eq V_smooth]
theorem freeG_eq (P k d : ℝ) (U : HH) :
    freeG P k d U = ((P*(1-k^2):ℝ):ℂ) • HH.p2 U + drive k d (HH.p1 U) := rfl

theorem graph_of_mass {P k d : ℝ} {u v : Block}
    (a : mass Wave.Even ((freeze P k d u).1 - v.1) = u.1)
    (g : mass H10 ((freeze P k d u).2 - v.2) = P • u.2) :
    Graph P k d (vec u) (vec v) := by
  constructor
  · intro x
    have e := mass_form (up x) ((freeze P k d u).1-v.1)
    rw [a,inner_decomp] at e
    change ⟪H1.toL2 x,H1.toL2 (HH.p1 (vec u))⟫ + ⟪H1.d x,H1.d (HH.p1 (vec u))⟫ =
      ⟪H1.toL2 x,H1.toL2 (freeA k d (vec u) - HH.p1 (vec v))⟫ at e
    rw [freeA_eq,map_sub,map_add,map_add,map_smul,mulH_toL2,inner_sub_right,inner_add_right,
      inner_add_right,inner_smul_right] at e
    rw [Q,ipk,map_sub,inner_sub_right]
    push_cast at e; linear_combination e
  intro x
  have e := mass_form x ((freeze P k d u).2-v.2)
  rw [g,show P • u.2 = (P:ℂ) • u.2 from rfl,inner_smul_right,inner_decomp] at e
  change (P:ℂ)*(⟪H1.toL2 (x:H1),H1.toL2 (HH.x (vec u))⟫ +
    ⟪H1.d (x:H1),H1.d (HH.x (vec u))⟫) =
      ⟪H1.toL2 (x:H1),H1.toL2 ((freeG P k d (vec u) - HH.p2 (vec v) : H10) : H1)⟫ at e
  rw [freeG_eq,Submodule.coe_sub,Submodule.coe_add,Submodule.coe_smul_of_tower,
    map_sub,map_add,map_smul,inner_sub_right,inner_add_right,inner_smul_right] at e
  rw [ipk,lost,Submodule.coe_sub,map_sub,inner_sub_right,HH.x_eq]
  rw [HH.x_eq] at e
  push_cast at e
  linear_combination e

variable {P k d S K : ℝ}

def residualOp (P S K k d t : ℝ) : Block →L[ℂ] Block :=
  perturb Wave.Even H10 P S K t - freeze P k d

theorem avg_map {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (L : X →L[ℂ] Y) {y : ℝ → X} (cy : Continuous y) (h t : ℝ) :
    Comoving.avg (fun s => L (y s)) h t = L (Comoving.avg y h t) :=
  L.intervalIntegral_comp_comm
    ((show Continuous (fun r => y (t+h*r)) by fun_prop).intervalIntegrable 0 1 (μ := volume))

theorem diff_map {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) (y : ℝ → X) (h t : ℝ) :
    Comoving.diff (fun s => L (y s)) h t = L (Comoving.diff y h t) := by
  rw [Comoving.diff,Comoving.diff,ContinuousLinearMap.map_smul_of_tower,map_sub]

set_option maxHeartbeats 600000 in
theorem material_forced (hs : 0 < S) (hk : 0 < K) (k d : ℝ)
    {x : Block} {y : ℝ → Block} (b : Differential Wave.Even H10 P S K x y)
    (cy : Continuous y) : Forced P k d (fun t => vec (y t))
      (fun t => vec (residualOp P S K k d t (y t))) := by
  let u := fun s => perturb Wave.Even H10 P S K s (y s)
  let z := fun s => residualOp P S K k d s (y s)
  have cu : Continuous u := (perturb_cont Wave.Even H10 P hs hk).clm_apply cy
  have cz : Continuous z := cu.sub ((freeze P k d).continuous.comp cy)
  refine ⟨vecL.continuous.comp cy,vecL.continuous.comp cz,fun h hh t ht => ?_⟩
  have a := All.average_one (mass Wave.Even) cy.fst cu.fst (fun s p => (b.2.2 s p).1) hh ht
  have g := average_mass (mass H10) cy.snd cu.snd (ν := P) (fun s p => (b.2.2 s p).2) hh ht
  have a1 {w : ℝ → Block} (c : Continuous w) :
      Comoving.avg (fun s => (w s).1) h t = (Comoving.avg w h t).1 :=
    avg_map (ContinuousLinearMap.fst ℂ Wave.Even H10) c h t
  have a2 {w : ℝ → Block} (c : Continuous w) :
      Comoving.avg (fun s => (w s).2) h t = (Comoving.avg w h t).2 :=
    avg_map (ContinuousLinearMap.snd ℂ Wave.Even H10) c h t
  have f1 : Comoving.diff (fun s => (y s).1) h t = (Comoving.diff y h t).1 :=
    diff_map (ContinuousLinearMap.fst ℂ Wave.Even H10) y h t
  have f2 : Comoving.diff (fun s => (y s).2) h t = (Comoving.diff y h t).2 :=
    diff_map (ContinuousLinearMap.snd ℂ Wave.Even H10) y h t
  rw [a1 cu,a1 cy,f1] at a
  rw [a2 cu,a2 cy,f2] at g
  have l : Comoving.avg z h t = Comoving.avg u h t - freeze P k d (Comoving.avg y h t) := by
    rw [← avg_map _ cy]
    unfold Comoving.avg
    exact intervalIntegral.integral_sub
      ((show Continuous (fun r => u (t+h*r)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun r => freeze P k d (y (t+h*r))) from
        (freeze P k d).continuous.comp (by fun_prop)).intervalIntegrable _ _)
  change Graph P k d (Comoving.avg (fun t => vecL (y t)) h t)
    (Comoving.diff (fun t => vecL (y t)) h t - Comoving.avg (fun t => vecL (z t)) h t)
  rw [avg_map _ cy,diff_map,avg_map _ cz,l,← map_sub]
  apply graph_of_mass
  · simp only [Prod.fst_sub]
    rw [show ∀ a b c : Wave.Even, a-(b-(c-a)) = c-b from by intros; abel]
    exact a
  simp only [Prod.snd_sub]
  rw [show ∀ a b c : H10, a-(b-(c-a)) = c-b from by intros; abel]
  exact g

end Stagnation.Grow
