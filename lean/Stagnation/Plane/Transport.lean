import Stagnation.Plane.Divergence

/-! Compact time-dependent solenoidal tests carried by the stagnation
flow. The extra diagonal term is the velocity of the test basis. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {Φ : Plane → Vec}

def pushed (t : ℝ) (Φ : Plane → Vec) (x : Plane) := Dv t (Φ (sweep (-t) x))

theorem Nice.push (h : Nice Φ) (t : ℝ) : Nice (pushed t Φ) :=
  ⟨(Dv t).contDiff.comp (h.1.comp (affine (-t)).contDiff),
    (h.2.comp_homeomorph (sweepHomeo t)).comp_left (g := Dv t) (map_zero _)⟩

theorem Nice.push_d (h : Nice Φ) (t : ℝ) (x a : Plane) :
    dir a (pushed t Φ) x = Dv t (fderiv ℝ Φ (sweep (-t) x) (affine (-t) a)) := by
  have g := ((h.1.differentiable (by simp)) _).hasFDerivAt.comp x (affine (-t)).hasFDerivAt
  have e : fderiv ℝ (pushed t Φ) x = _ := ((Dv t).hasFDerivAt.comp x g).fderiv
  rw [dir,e]; rfl

theorem Nice.push_r (h : Nice Φ) (t : ℝ) :
    dr (pushed t Φ) = fun x => Real.exp t • pushed t (dr Φ) x := by
  funext x
  change dir (1,0) (pushed t Φ) x = _
  rw [h.push_d,show affine (-t) (1,0) = Real.exp t • ((1,0) : Plane) by simp [affine],
    map_smul,map_smul]
  rfl

theorem Nice.push_y (h : Nice Φ) (t : ℝ) :
    dy (pushed t Φ) = fun x => Real.exp (-t) • pushed t (dy Φ) x := by
  funext x
  change dir (0,1) (pushed t Φ) x = _
  rw [h.push_d,show affine (-t) (0,1) = Real.exp (-t) • ((0,1) : Plane) by simp [affine],
    map_smul,map_smul]
  rfl

theorem Nice.push_div (h : Nice Φ) (d : divTest Φ) (t : ℝ) : divTest (pushed t Φ) := by
  intro x
  rw [h.push_r,h.push_y]
  simp only [pushed,Dv_eq,PiLp.smul_apply,smul_eq_mul]
  change Real.exp t*(Real.exp (-t)*dr Φ (sweep (-t) x) 0) +
    Real.exp (-t)*(Real.exp t*dy Φ (sweep (-t) x) 1) = 0
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add,add_neg_cancel,neg_add_cancel,
    Real.exp_zero,one_mul,one_mul]
  exact d _

theorem Nice.push_lap (h : Nice Φ) (t : ℝ) (x : Plane) :
    lap (pushed t Φ) x = Real.exp t^2 • pushed t (dr (dr Φ)) x +
      Real.exp (-t)^2 • pushed t (dy (dy Φ)) x := by
  have g := (h.r.push t).1.differentiable (by simp) x
  have f := (h.y.push t).1.differentiable (by simp) x
  have a : dr (dr (pushed t Φ)) x = Real.exp t • dr (pushed t (dr Φ)) x := by
    rw [h.push_r,dr,dr,fderiv_fun_const_smul g]; rfl
  have b : dy (dy (pushed t Φ)) x = Real.exp (-t) • dy (pushed t (dy Φ)) x := by
    rw [h.push_y,dy,dy,fderiv_fun_const_smul f]; rfl
  rw [lap,a,b,h.r.push_r,h.y.push_y,smul_smul,smul_smul,sq,sq]

theorem Nice.push_gen (h : Nice Φ) (t : ℝ) (x : Plane) :
    gen (pushed t Φ) x = pushed t (gen Φ) x := by
  rw [gen,h.push_r,h.push_y]
  simp only [pushed,gen,sweep_eq,neg_neg,map_sub,map_smul,smul_smul]
  rw [mul_comm x.1,mul_comm x.2]

theorem Nice.push_field (h : Nice Φ) (t : ℝ) :
    asField (h.push t) = D t (pull (-t) (asField h)) := by
  apply Lp.ext
  filter_upwards [asField_ae (h.push t),liftV_ae (Dv t) (pull (-t) (asField h)),
    pull_ae (-t) (asField h),(sweep_pres (-t)).quasiMeasurePreserving.ae (asField_ae h)]
    with x a b c d
  rw [a,D,b,c,d]; rfl

theorem Nice.push_pair (h : Nice Φ) (t : ℝ) (v : Field) :
    ⟪asField (h.push t),v⟫_ℝ = ⟪asField h,D t (pull t v)⟫_ℝ := by
  rw [h.push_field,D,liftV_pull (Dv t) (-t) (asField h) |>.symm,pull_adj,neg_neg]
  exact D_adj _ _ _

theorem Nice.push_deriv (h : Nice Φ) (t : ℝ) :
    HasDerivAt (fun u => asField (h.push u))
      (D t (J (pull (-t) (asField h))) + asField (h.gen_nice.push t)) t := by
  simp_rw [h.push_field,h.gen_nice.push_field]
  exact (D_deriv t).clm_apply (h.pull_deriv t)

def timeVec (t : ℝ) (Φ : Plane → Vec) (x : Plane) :=
  Jv (pushed t Φ x) + pushed t (gen Φ) x

theorem Nice.time_ae (h : Nice Φ) (t : ℝ) :
    ∀ᵐ x ∂volume, (D t (J (pull (-t) (asField h))) +
      asField (h.gen_nice.push t) : Field) x = timeVec t Φ x := by
  let v := pull (-t) (asField h)
  have e : D t (J v) = J (D t v) := by
    apply Lp.ext
    filter_upwards [liftV_ae (Dv t) (J v),liftV_ae Jv v,liftV_ae Jv (D t v),
      liftV_ae (Dv t) v] with x a b c d
    exact a.trans ((congrArg (Dv t) b).trans ((Dv_J t _).symm.trans
      ((congrArg Jv d.symm).trans c.symm)))
  change ∀ᵐ x ∂volume, (D t (J v)+asField (h.gen_nice.push t) : Field) x = _
  rw [e,show D t v = asField (h.push t) from (h.push_field t).symm]
  filter_upwards [Lp.coeFn_add (J (asField (h.push t))) (asField (h.gen_nice.push t)),
    liftV_ae Jv (asField (h.push t)),asField_ae (h.push t),asField_ae (h.gen_nice.push t)]
    with x a b c d
  rw [a,Pi.add_apply,J,b,c,d]; rfl

theorem Nice.total_stretch (h : Nice Φ) (σ ν t : ℝ) (x : Plane) :
    timeVec t Φ x + stretch σ ν (pushed t Φ) x =
      (1+σ) • Jv (pushed t Φ x) + ν • (Real.exp t^2 • pushed t (dr (dr Φ)) x +
        Real.exp (-t)^2 • pushed t (dy (dy Φ)) x) := by
  rw [timeVec,← h.push_gen,stretch,h.push_lap]
  change _ + ((-x.1) • _ + x.2 • _ + σ • Jv (pushed t Φ x) + _) = _
  rw [gen,neg_smul,add_smul,one_smul]
  abel

end Stagnation.Cartesian
