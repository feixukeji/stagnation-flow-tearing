import Stagnation.Work
import Stagnation.Integrated
import Stagnation.Cone
import Stagnation.Frequency

/-! A bound independent of frequency on the physical energy of solutions.
This estimate suffices at fixed S. It is not the large-S peak estimate. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation.Comoving

theorem gronwall {C T : ℝ} {g : ℝ → ℝ} (c : Continuous g) (hc : 0 ≤ C)
    (e : ∀ t ≥ 0, g t - g 0 ≤ ∫ s in (0:ℝ)..t, C*g s) (ht : 0 ≤ T) :
    g T ≤ g 0 * Real.exp (C*T) := by
  let v := fun t => -(g 0 + ∫ s in (0:ℝ)..t, C*g s)
  have a : Continuous (fun s => C*g s) := continuous_const.mul c
  have d : ∀ t, HasDerivAt v (-(C*g t)) t := fun t =>
    ((intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable 0 t)
      a.aestronglyMeasurable.stronglyMeasurableAtFilter a.continuousAt).const_add (g 0)).fun_neg
  have b : Continuous v := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have r : ∀ t ≥ 0, v t ≤ -g t := fun t p => by unfold v; linarith [e _ p]
  have z := comparison b.continuousOn
    (show ContinuousOn (fun t => C*t) (Icc 0 T) by fun_prop)
    (mul_zero _) (fun t h => ⟨_,_,d t,(hasDerivAt_id' t).const_mul C,
      by linarith [mul_le_mul_of_nonneg_left (r t h.1.le) hc]⟩)
    (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩)
  have v0 : v 0 = -g 0 := by simp [v]
  rw [v0] at z
  linarith [r T ht]

variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]
variable {P S k T : ℝ}

theorem total_cont {y : ℝ → X × Y} (S k : ℝ) (cy : Continuous y) :
    Continuous (fun t => total S k t (y t)) :=
  (en_cont (c_cont S k) cy.fst).add (en_cont (c_cont S k) cy.snd)

theorem energy_ineq (hX : H10 ≤ X) (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k)
    {x : X × Y} {y : ℝ → X × Y} (d : Differential X Y P S k x y)
    (cy : Continuous y) (hT : 0 ≤ T) :
    total S k T (y T) - total S k 0 (y 0) ≤
      ∫ t in (0:ℝ)..T, 2*crude S*total S k t (y t) := by
  let f := fun t => perturb X Y P S k t (y t)
  have cf : Continuous f := (perturb_cont X Y P hs hk).clm_apply cy
  have a := c_cont S k
  have b := c_decreasing S k
  have e1 := integrated a b one_pos.le cy.fst cf.fst
    (fun s h => by rw [one_smul]; exact (d.2.2 s h).1) hT
  have e2 := integrated a b hp cy.snd cf.snd (fun s h => (d.2.2 s h).2) hT
  let p := fun t => 2*(form (c S k t) (y t).1 (f t).1 - 1*en (c S k t) (y t).1)
  let q := fun t => 2*(form (c S k t) (y t).2 (f t).2 - P*en (c S k t) (y t).2)
  have cp : Continuous p := continuous_const.mul ((form_cont a cy.fst cf.fst).sub
    (continuous_const.mul (en_cont a cy.fst)))
  have cq : Continuous q := continuous_const.mul ((form_cont a cy.snd cf.snd).sub
    (continuous_const.mul (en_cont a cy.snd)))
  have u : Continuous (fun t => 2*crude S*total S k t (y t)) :=
    continuous_const.mul (total_cont S k cy)
  have r : (∫ t in (0:ℝ)..T, p t + q t) ≤ ∫ t in (0:ℝ)..T, 2*crude S*total S k t (y t) := by
    apply intervalIntegral.integral_mono_on hT ((cp.add cq).intervalIntegrable _ _)
      (u.intervalIntegrable _ _)
    intro t _
    rw [mul_assoc (2:ℝ)]
    unfold p q
    simp only [Pi.add_apply]
    rw [← mul_add,one_mul]
    exact mul_le_mul_of_nonneg_left (work_bound hX hp hs hk t (y t).1 (y t).2) (by norm_num)
  rw [intervalIntegral.integral_add (cp.intervalIntegrable _ _) (cq.intervalIntegrable _ _)] at r
  refine le_trans ?_ r
  refine le_trans ?_ (add_le_add e1 e2)
  unfold total
  exact le_of_eq (by ring)

theorem uniform_energy (hX : H10 ≤ X) (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k)
    {x : X × Y} {y : ℝ → X × Y} (d : Differential X Y P S k x y) (hT : 0 ≤ T) :
    total S k T (y T) ≤ total S k 0 x * Real.exp (2*crude S*T) := by
  let z := fun t => y (max t 0)
  have c : Continuous z := d.2.1.comp_continuous (continuous_id.max continuous_const)
    (fun t => mem_Ici.mpr (le_max_right t 0))
  have e : ∀ t ≥ 0, z t = y t := fun t ht => by simp [z,ht]
  have z0 : z 0 = x := (e 0 le_rfl).trans d.1
  have w : Differential X Y P S k x z := by
    refine ⟨z0,c.continuousOn,fun t ht => ?_⟩
    rw [e t ht.le]
    have p : z =ᶠ[𝓝 t] y := by
      filter_upwards [Ioi_mem_nhds ht] with s h using e s (le_of_lt h)
    exact ⟨(d.2.2 t ht).1.congr_of_eventuallyEq (p.mono fun _ h => by simp [h]),
      (d.2.2 t ht).2.congr_of_eventuallyEq (p.mono fun _ h => by simp [h])⟩
  have a := gronwall (total_cont S k c) (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (crude_pos S).le)
    (fun _ ht => energy_ineq hX hp hs hk w c ht) hT
  rwa [e T hT,z0] at a

/-- A single physical trajectory (without the longitudinal Plancherel factor). -/
def physicalSq (S k t : ℝ) (z : X × Y) := Real.exp t * total S k (clock t) z

theorem frequency_uniform (hX : H10 ≤ X) (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < k)
    {x : X × Y} {y : ℝ → X × Y} (d : Differential X Y P S k x y) (hT : 0 ≤ T) :
    physicalSq S k T (y (clock T)) ≤ physicalSq S k 0 x *
      Real.exp (T + 2*crude S*clock T) := by
  have ht : 0 ≤ clock T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    (by norm_num)
  rw [physicalSq,physicalSq,show clock 0 = 0 by simp [clock], Real.exp_zero,one_mul,Real.exp_add]
  exact (mul_le_mul_of_nonneg_left (uniform_energy hX hp hs hk d ht)
    (Real.exp_pos _).le).trans_eq (by ring)

end Stagnation.Comoving
