import Stagnation.Uniform

/-! Flux and vorticity in the transported variables. Tests in the velocity
equation have a weak second derivative in H¹. This allows us to test Lg
even at the energy regularity. -/
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Comoving

variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]
variable {P S k t : ℝ}

theorem inner_mass (v w : X) : ⟪mass X v,w⟫_ℂ = ⟪val X v,val X w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (val X) _ _

theorem ell_sym (a : ℝ) (v w : X) :
    ⟪elliptic X a v,w⟫_ℂ = ⟪v,elliptic X a w⟫_ℂ := by
  rw [← inner_conj_symm,elliptic_form,elliptic_form,map_add,map_mul,Complex.conj_ofReal,
    inner_conj_symm,inner_conj_symm]

theorem ell_decomp (a : ℝ) (v w : X) : ⟪v,elliptic X a w⟫_ℂ =
    ⟪v,w⟫_ℂ + ((a:ℂ)-1)*⟪v,mass X w⟫_ℂ := by
  rw [elliptic_form,inner_decomp v w,mass_form]; ring

theorem flux_rhs (hX : H10 ≤ X) (S k t : ℝ) (x : X) (y : Y) (v : X) :
    ⟪v,mass X (aPart X Y S k t (x,y))-x⟫_ℂ =
      -(⟪v,elliptic X (c S k t) x⟫_ℂ) +
        coupling k t * ⟪val X v,field t (val Y y)⟫_ℂ := by
  have a : val X (flux X Y t y) = field t (val Y y) := by
    change H1.toL2 (flux X Y t y : H1) = _
    rw [flux_eq hX,mulH_toL2,B_field]; rfl
  rw [inner_sub_right,mass_form,ell_decomp,mass_form]
  change ⟪val X v,val X (((1-c S k t:ℝ):ℂ) • x +
    (coupling k t:ℂ) • flux X Y t y)⟫_ℂ - _ = _
  rw [map_add,map_smul,map_smul,a,inner_add_right,inner_smul_right,inner_smul_right]
  push_cast; ring

def vorticityRHS (P S k t : ℝ) (x : X) (y : Y) (v w : Y) : ℂ :=
  -(P:ℂ)*⟪w,elliptic Y (c S k t) y⟫_ℂ -
    2*(r t:ℂ)^2 * ⟪v,elliptic Y (c S k t) y⟫_ℂ +
    4*(r t:ℂ)^2 * c S k t * ⟪v,mass Y y⟫_ℂ -
    coupling k t * ⟪v,force X Y S k t x⟫_ℂ

theorem test_ell {b : ℝ} {v w : Y} (e : mass Y w = elliptic Y b v) (u : Y) :
    ⟪w,mass Y u⟫_ℂ = ⟪v,elliptic Y b u⟫_ℂ := by
  rw [mass_form,← inner_mass,e,ell_sym]

theorem momentum_rhs (hs : 0 < S) (hk : 0 < k) (P t : ℝ) (x : X) (y : Y)
    {v w : Y} (e : mass Y w = elliptic Y (c S k t) v) :
    ⟪w,mass Y (gPart X Y P S k t (x,y)) - P • y⟫_ℂ = vorticityRHS P S k t x y v w := by
  let b := c S k t
  rw [inner_sub_right,test_ell e,show P • y = (P:ℂ) • y from rfl,inner_smul_right]
  change ⟪v,elliptic Y b ((((P*(1-b)-2*r t^2:ℝ):ℂ) • y) + inverse Y b
    (((4*r t^2*b:ℝ):ℂ) • mass Y y - (coupling k t:ℂ) • force X Y S k t x))⟫_ℂ - _ = _
  rw [map_add,map_smul,inverse_eq Y (c_pos hs hk t),inner_add_right,inner_smul_right,
    inner_sub_right,inner_smul_right,inner_smul_right]
  unfold vorticityRHS b
  rw [ell_decomp (c S k t) w,test_ell e]
  push_cast; ring

/-- Equivalent formulation with a fixed spatial test. In the second
equation the wave number is frozen in the pairing at the instant t. -/
def Tested (P S k : ℝ) (z : X × Y) (y : ℝ → X × Y) : Prop :=
  y 0 = z ∧ ContinuousOn y (Ici 0) ∧
  ∀ t > 0,
    (∀ u : X, HasDerivAt (fun s => ⟪val X u,val X (y s).1⟫_ℂ)
      (-(⟪u,elliptic X (c S k t) (y t).1⟫_ℂ) +
        coupling k t * ⟪val X u,field t (val Y (y t).2)⟫_ℂ) t) ∧
    (∀ v w : Y, mass Y w = elliptic Y (c S k t) v →
      HasDerivAt (fun s => ⟪v,elliptic Y (c S k t) (y s).2⟫_ℂ)
        (vorticityRHS P S k t (y t).1 (y t).2 v w) t)

theorem test_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : ℝ → E} {a : E} (d : HasDerivAt u a t) (v : E) :
    HasDerivAt (fun s => ⟪v,u s⟫_ℂ) (⟪v,a⟫_ℂ) t := by
  have z := hd_clm (hasDerivAt_const t (innerSL ℂ v)) d
  simp only [zero_apply,zero_add,innerSL_apply_apply] at z
  exact z

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 450000 in
theorem of_test_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {u f : ℝ → E} (cu : ContinuousOn u (Ici 0)) (cf : ContinuousOn f (Ici 0))
    (d : ∀ t > 0, ∀ v : E, HasDerivAt (fun s => ⟪v,u s⟫_ℂ) (⟪v,f t⟫_ℂ) t)
    (ht : 0 < t) : HasDerivAt u (f t) t := by
  let a := t/2
  have p : 0 < a := half_pos ht
  have i : ∀ x > a, IntervalIntegrable f volume a x := by
    intro x hx
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hx.le]
      exact cf.mono fun _ hy => (p.le.trans hy.1))
  have e : ∀ x > a, u x = u a + ∫ s in a..x, f s := by
    intro x hx
    apply ext_inner_left ℂ
    intro v
    have c := (innerSL ℂ v).continuous.comp_continuousOn cu
    have k := (innerSL ℂ v).continuous.comp_continuousOn cf
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => ⟪v,u s⟫_ℂ)
      (f' := fun s => ⟪v,f s⟫_ℂ) hx.le (c.mono fun _ h => p.le.trans h.1)
      (fun s h => d s (p.trans h.1) v) (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hx.le]; exact k.mono fun _ hy => p.le.trans hy.1))
    have m := (innerSL ℂ v).intervalIntegral_comp_comm (i x hx)
    simp only [innerSL_apply_apply] at m
    rw [inner_add_right,← m,eq]; abel
  have b : a < t := half_lt_self ht
  have ct := cf.continuousAt (Ici_mem_nhds ht)
  have h := intervalIntegral.integral_hasDerivAt_right (i t b)
    ((cf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi _ ht) ct
  exact (h.const_add (u a)).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds b] with x hx using e x hx)

end Stagnation.Comoving
