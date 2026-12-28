import Stagnation.Plane.Actions

/-! Diagonal scaling which transports solenoidal tests. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Cartesian

def fstV : EndV := LinearMap.toContinuousLinearMap
  { toFun := fun v => !₂[v 0,0]
    map_add' := by intro a b; ext i; fin_cases i <;> simp
    map_smul' := by intro a b; ext i; fin_cases i <;> simp }

def sndV : EndV := LinearMap.toContinuousLinearMap
  { toFun := fun v => !₂[0,v 1]
    map_add' := by intro a b; ext i; fin_cases i <;> simp
    map_smul' := by intro a b; ext i; fin_cases i <;> simp }

def Dv (t : ℝ) : EndV := Real.exp (-t) • fstV + Real.exp t • sndV
def D (t : ℝ) := liftV (Dv t)

theorem Dv_eq (t : ℝ) (v : Vec) : Dv t v = !₂[Real.exp (-t)*v 0,Real.exp t*v 1] := by
  ext i
  rw [Dv,add_apply,smul_apply,smul_apply]
  change (Real.exp (-t) • (!₂[v 0,0] : Vec) + Real.exp t • (!₂[0,v 1] : Vec)) i = _
  fin_cases i <;> simp

theorem Dv_inverse (t : ℝ) (v : Vec) : Dv t (Dv (-t) v) = v := by
  rw [Dv_eq,Dv_eq,neg_neg]
  ext i
  fin_cases i <;> simp [← mul_assoc,← Real.exp_add]

theorem Dv_deriv (t : ℝ) : HasDerivAt Dv (Jv.comp (Dv t)) t := by
  refine ((((hasDerivAt_id' t).fun_neg.exp).smul_const fstV).fun_add
    ((hasDerivAt_id' t).exp.smul_const sndV)).congr_deriv ?_
  apply ContinuousLinearMap.ext
  intro v
  rw [add_apply,smul_apply,smul_apply,ContinuousLinearMap.comp_apply,Dv_eq]
  change _ • (!₂[v 0,0] : Vec) + _ • (!₂[0,v 1] : Vec) = !₂[-_,_]
  ext i; fin_cases i <;> simp

theorem Dv_J (t : ℝ) (v : Vec) : Jv (Dv t v) = Dv t (Jv v) := by
  rw [Dv_eq,Dv_eq]
  change (!₂[-(Real.exp (-t)*v 0),Real.exp t*v 1] : Vec) =
    !₂[Real.exp (-t)*(-v 0),Real.exp t*v 1]
  rw [mul_neg]

theorem D_adj (t : ℝ) (v w : Field) : ⟪D t v,w⟫_ℝ = ⟪v,D t w⟫_ℝ := by
  refine liftV_adjoint (fun x y => ?_) v w
  rw [Dv_eq,Dv_eq,PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  simp [Real.inner_apply]; ring

theorem D_inverse (t : ℝ) (v : Field) : D t (D (-t) v) = v := by
  apply Lp.ext
  filter_upwards [liftV_ae (Dv t) (D (-t) v),liftV_ae (Dv (-t)) v] with x h e
  exact h.trans ((congrArg (Dv t) e).trans (Dv_inverse _ _))

theorem D_eq (t : ℝ) : D t = Real.exp (-t) • liftV fstV + Real.exp t • liftV sndV := by
  apply ContinuousLinearMap.ext
  intro v
  rw [add_apply,smul_apply,smul_apply]
  apply Lp.ext
  filter_upwards [liftV_ae (Dv t) v,liftV_ae fstV v,liftV_ae sndV v,
    Lp.coeFn_add (Real.exp (-t) • liftV fstV v) (Real.exp t • liftV sndV v),
    Lp.coeFn_smul (Real.exp (-t)) (liftV fstV v),Lp.coeFn_smul (Real.exp t) (liftV sndV v)]
      with x a b c d e f
  rw [D,a,d,Pi.add_apply,e,f,Pi.smul_apply,Pi.smul_apply,b,c]
  rfl

theorem D_deriv (t : ℝ) : HasDerivAt D ((D t).comp J) t := by
  have e : D = fun s => Real.exp (-s) • liftV fstV + Real.exp s • liftV sndV := funext D_eq
  conv => arg 1; rw [e]
  refine ((((hasDerivAt_id' t).fun_neg.exp).smul_const (liftV fstV)).fun_add
    ((hasDerivAt_id' t).exp.smul_const (liftV sndV))).congr_deriv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [neg_mul,one_mul,mul_one,neg_smul,add_apply,neg_apply,smul_apply,
    ContinuousLinearMap.comp_apply]
  have a : liftV fstV (J v) = -liftV fstV v := by
    apply Lp.ext
    filter_upwards [liftV_ae fstV (J v),liftV_ae Jv v,liftV_ae fstV v,Lp.coeFn_neg (liftV fstV v)]
      with x h i j k
    rw [h,k,Pi.neg_apply,j,J,i]
    change (!₂[-v x 0,0] : Vec) = -(!₂[v x 0,0] : Vec)
    ext l; fin_cases l <;> simp
  have b : liftV sndV (J v) = liftV sndV v := by
    apply Lp.ext
    filter_upwards [liftV_ae sndV (J v),liftV_ae Jv v,liftV_ae sndV v] with x h i j
    rw [h,j,J,i]; rfl
  rw [D_eq,add_apply,smul_apply,smul_apply,a,b,smul_neg]
  simp

theorem D_cont : Continuous D :=
  continuous_iff_continuousAt.mpr fun t => (D_deriv t).continuousAt

theorem D_pair (t : ℝ) (v w : Field) :
    ⟪D (-t) v,D t w⟫_ℝ = ⟪v,w⟫_ℝ := by
  rw [← D_adj,D_inverse]

end Stagnation.Cartesian
