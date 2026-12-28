import MathlibImports
import Stagnation.Plane.Forward

/-! Measure-preserving changes of variables on the physical plane.
For uniqueness all norms are real physical L² norms. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
abbrev EndF := Field →L[ℝ] Field
abbrev EndV := Vec →L[ℝ] Vec

def sweep (t : ℝ) := scale (Real.exp (-t)) (Real.exp t)
theorem sweep_eq (t : ℝ) (x : Plane) : sweep t x = (Real.exp (-t)*x.1, Real.exp t*x.2) := rfl
theorem sweep_inv (t : ℝ) (x : Plane) : sweep t (sweep (-t) x) = x := by
  rw [sweep_eq,sweep_eq,← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  simp

theorem sweep_pres (t : ℝ) : MeasurePreserving (sweep t) volume volume := by
  refine ⟨scale_meas _ _,?_⟩
  rw [sweep,scale_map (Real.exp_pos _) (Real.exp_pos _),← Real.exp_add]
  simp

def pull (t : ℝ) : EndF :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (sweep_pres t)).toContinuousLinearMap

theorem pull_ae (t : ℝ) (v : Field) : ∀ᵐ x ∂volume, pull t v x = v (sweep t x) :=
  Lp.coeFn_compMeasurePreserving v (sweep_pres t)

theorem pull_cont {X : Type*} [TopologicalSpace X] {t : X → ℝ} {v : X → Field}
    {A : Set X} (a : ContinuousOn t A) (c : ContinuousOn v A) :
    ContinuousOn (fun x => pull (t x) (v x)) A := by
  let g : ℝ → C(Plane,Plane) := fun u => ⟨sweep u,by unfold sweep scale; fun_prop⟩
  have k : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : ℝ × Plane => (Real.exp (-x.1)*x.2.1,Real.exp x.1*x.2.2))
    fun_prop
  exact c.compMeasurePreservingLp (k.comp_continuousOn a) (fun x => sweep_pres _) (by norm_num)

theorem pull_const (v : Field) : Continuous (fun t => pull t v) :=
  continuousOn_univ.mp (pull_cont continuousOn_id continuousOn_const)

theorem pull_inv (t : ℝ) (v : Field) : pull t (pull (-t) v) = v := by
  apply Lp.ext
  filter_upwards [pull_ae t (pull (-t) v),
    (sweep_pres t).quasiMeasurePreserving.ae (pull_ae (-t) v)] with x a b
  rw [a,b]
  have e := sweep_inv (-t) x
  rw [neg_neg] at e
  rw [e]

theorem pull_ip (t : ℝ) (v w : Field) : ⟪pull t v,pull t w⟫_ℝ = ⟪v,w⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (sweep_pres t)).inner_map_map v w

theorem pull_adj (t : ℝ) (v w : Field) : ⟪pull t v,w⟫_ℝ = ⟪v,pull (-t) w⟫_ℝ := by
  rw [← pull_ip t v (pull (-t) w),pull_inv]

def move (z : Plane) : EndF :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_left (volume : Measure Plane) z)).toContinuousLinearMap

theorem move_ae (z : Plane) (v : Field) : ∀ᵐ x ∂volume, move z v x = v (z+x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_add_left _ z)

theorem move_cont (v : Field) : Continuous (fun z => move z v) := by
  let g : Plane → C(Plane,Plane) := fun z => ⟨(z+·),by fun_prop⟩
  have k : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (show Continuous (fun x : Plane × Plane => x.1+x.2) by fun_prop)
  exact (continuous_const (y := v)).compMeasurePreservingLp k
    (fun x => measurePreserving_add_left _ x) (by norm_num)

theorem move_zero (v : Field) : move 0 v = v := by
  apply Lp.ext
  filter_upwards [move_ae 0 v] with x h using h.trans (by rw [zero_add])

theorem move_add (a b : Plane) (v : Field) : move a (move b v) = move (b+a) v := by
  apply Lp.ext
  filter_upwards [move_ae a (move b v),move_ae (b+a) v,
    (measurePreserving_add_left volume a).quasiMeasurePreserving.ae (move_ae b v)]
    with x h i j
  rw [h,i,j,add_assoc]

theorem move_ip (z : Plane) (v w : Field) : ⟪move z v,move z w⟫_ℝ = ⟪v,w⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_left volume z)).inner_map_map v w

theorem move_adj (z : Plane) (v w : Field) : ⟪move z v,w⟫_ℝ = ⟪v,move (-z) w⟫_ℝ := by
  rw [← move_ip z v (move (-z) w),move_add,neg_add_cancel,move_zero]

theorem move_norm (z : Plane) (v : Field) : ‖move z v‖ = ‖v‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_left volume z)).norm_map v

def liftV (A : EndV) : EndF := A.compLpL 2 volume

theorem liftV_ae (A : EndV) (v : Field) : ∀ᵐ x ∂volume, liftV A v x = A (v x) :=
  A.coeFn_compLpL v

theorem liftV_move (A : EndV) (z : Plane) (v : Field) :
    move z (liftV A v) = liftV A (move z v) := by
  apply Lp.ext
  filter_upwards [move_ae z (liftV A v),liftV_ae A (move z v),move_ae z v,
    (measurePreserving_add_left volume z).quasiMeasurePreserving.ae (liftV_ae A v)]
      with x a b c d
  rw [a,b,c,d]

theorem liftV_pull (A : EndV) (t : ℝ) (v : Field) :
    pull t (liftV A v) = liftV A (pull t v) := by
  apply Lp.ext
  filter_upwards [pull_ae t (liftV A v),liftV_ae A (pull t v),pull_ae t v,
    (sweep_pres t).quasiMeasurePreserving.ae (liftV_ae A v)] with x a b c d
  rw [a,b,c,d]

theorem liftV_adjoint {A B : EndV} (h : ∀ v w, ⟪A v,w⟫_ℝ = ⟪v,B w⟫_ℝ) (v w : Field) :
    ⟪liftV A v,w⟫_ℝ = ⟪v,liftV B w⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [liftV_ae A v,liftV_ae B w] with x a b
  rw [a,b,h]

def Jv : EndV := LinearMap.toContinuousLinearMap
  { toFun := fun v => !₂[-v 0,v 1]
    map_add' := by intro a b; ext i; fin_cases i <;> simp [add_comm]
    map_smul' := by intro a b; ext i; fin_cases i <;> simp }
def Hv : EndV := LinearMap.toContinuousLinearMap
  { toFun := fun v => !₂[0,v 0]
    map_add' := by intro a b; ext i; fin_cases i <;> simp
    map_smul' := by intro a b; ext i; fin_cases i <;> simp }
def J := liftV Jv
def H := liftV Hv

theorem J_adj (v w : Field) : ⟪J v,w⟫_ℝ = ⟪v,J w⟫_ℝ := by
  refine liftV_adjoint (fun x y => ?_) v w
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  change ⟪-x 0,y 0⟫_ℝ + ⟪x 1,y 1⟫_ℝ = ⟪x 0,-y 0⟫_ℝ + ⟪x 1,y 1⟫_ℝ
  rw [inner_neg_left,inner_neg_right]

end Stagnation.Cartesian
