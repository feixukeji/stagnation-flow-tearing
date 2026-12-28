import Stagnation.All.Quadratic

/-! Energy comparison on a finite time interval, with an optional
time-independent quadratic penalty on the flux. -/
open MeasureTheory Set Filter Topology Tearing
open Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.All
variable {X Y : Submodule ℂ H1} [CompleteSpace X] [CompleteSpace Y]
variable {P S K s T : ℝ}

def energy (R : Correction) (S K s : ℝ) (w : X × Y) :=
  corrected R (c S K s) s w.1 + en (c S K s) w.2

def bill (R : Correction) (S K s : ℝ) (w : X × Y) (j : X) :=
  2*(cost R (c S K s) s w.1 j + 2*en (c S K s) w.2 +
    coupling K s * (⟪(pot s - R.op s) (val X w.1),val X (flux X Y s w.2)⟫_ℂ).re)

theorem residual_a (S K s : ℝ) (x : X) (y : Y) :
    residual (c S K s) x (aPart X Y S K s (x,y)) =
      (coupling K s:ℂ) • flux X Y s y := by
  change ((1-c S K s:ℝ):ℂ) • x + (coupling K s:ℂ) • flux X Y s y -
      ((1-c S K s:ℝ):ℂ) • x = _
  abel

theorem kinetic (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K) (s : ℝ) (x : X) (y : Y) :
    form (c S K s) y (gPart X Y P S K s (x,y)) - P*en (c S K s) y ≤
    2*en (c S K s) y - coupling K s * (⟪y,force X Y S K s x⟫_ℂ).re := by
  rw [work_g hs hk]
  have hc := (c_pos hs hk s).le
  have hy := en_nonneg hc y
  have a : c S K s * ‖val Y y‖^2 ≤ en (c S K s) y := le_add_of_nonneg_left (sq_nonneg _)
  have b : r s^2 ≤ 1 := pow_le_one₀ (r_pos _).le (r_le _)
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (r s)),
    mul_le_mul_of_nonneg_right b hy,mul_nonneg (mul_nonneg hp hc) hy]

theorem bill_bound (R : Correction) (hX : H10 ≤ X) (h : Opposite X Y)
    (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K) (s : ℝ) (x : X) (y : Y) (j : X) :
    production R (c S K s) s x (aPart X Y S K s (x,y)) j +
    2*(form (c S K s) y (gPart X Y P S K s (x,y)) - P*en (c S K s) y) ≤
      bill R S K s (x,y) j := by
  simp only [production,residual_a,form_smul,map_smul,inner_smul_right,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,bill,sub_apply,inner_sub_left,Complex.sub_re]
  linarith only [kinetic hp hs hk s x y,congrArg (coupling K s * ·) (cancel hX h S K s x y)]

theorem energy_cont (R : Correction) (S K : ℝ) {w : ℝ → X × Y} (cw : Continuous w) :
    Continuous (fun s => energy R S K s (w s)) :=
  (corrected_cont R (c_cont S K) continuous_id cw.fst).add (en_cont (c_cont S K) cw.snd)

theorem extend_solution {x : X × Y} {w : ℝ → X × Y} (d : Differential X Y P S K x w) :
    ∃ u : ℝ → X × Y, Continuous u ∧ Differential X Y P S K x u ∧ ∀ s ≥ 0, u s = w s := by
  let u := fun s => w (max s 0)
  have a : Continuous u := d.2.1.comp_continuous (continuous_id.max continuous_const)
    (fun s => mem_Ici.mpr (le_max_right s 0))
  have e : ∀ s ≥ 0, u s = w s := fun s hs => by simp [u,hs]
  refine ⟨u,a,⟨(e 0 le_rfl).trans d.1,a.continuousOn,fun s hs => ?_⟩,e⟩
  rw [e s hs.le]
  have p : u =ᶠ[𝓝 s] w := by
    filter_upwards [Ioi_mem_nhds hs] with r h using e r (le_of_lt h)
  exact ⟨(d.2.2 s hs).1.congr_of_eventuallyEq (p.mono fun _ h => by simp [h]),
    (d.2.2 s hs).2.congr_of_eventuallyEq (p.mono fun _ h => by simp [h])⟩

set_option maxHeartbeats 700000 in
theorem energy_integral (R : Correction) (hX : H10 ≤ X) (h : Opposite X Y)
    (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K)
    {x : X × Y} {w : ℝ → X × Y} (d : Differential X Y P S K x w) (cw : Continuous w)
    {j : ℝ → X} (cj : Continuous j) {g : ℝ → ℝ} (cg : Continuous g)
    (hT : 0 ≤ T) (e : ∀ s ∈ Icc 0 T, bill R S K s (w s) (j s) ≤ g s) :
    energy R S K T (w T) - energy R S K 0 (w 0) ≤ ∫ s in (0:ℝ)..T, g s := by
  let f := fun s => perturb X Y P S K s (w s)
  have cf : Continuous f := (perturb_cont X Y P hs hk).clm_apply cw
  have l := corrected_integral R S K cw.fst cf.fst cj (fun s p => (d.2.2 s p).1) hT
  have a := c_cont S K
  have r := integrated a (c_decreasing S K) hp cw.snd cf.snd (fun s p => (d.2.2 s p).2) hT
  have ca := production_cont R a continuous_id cw.fst cf.fst cj
  dsimp only [id] at ca
  have cb : Continuous (fun s => 2*(form (c S K s) (w s).2 (f s).2 -
      P*en (c S K s) (w s).2)) :=
    continuous_const.mul ((form_cont a cw.snd cf.snd).sub (continuous_const.mul (en_cont a cw.snd)))
  refine le_trans (le_trans (le_of_eq (by unfold energy; ring)) (add_le_add l r)) ?_
  rw [← intervalIntegral.integral_add (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on hT ((ca.add cb).intervalIntegrable _ _)
    (cg.intervalIntegrable _ _) ?_
  exact fun s p => (bill_bound R hX h hp hs hk s (w s).1 (w s).2 (j s)).trans (e s p)

theorem bounded_gronwall {g : ℝ → ℝ} {C : ℝ} (cg : Continuous g) (hc : 0 ≤ C)
    (e : ∀ s ∈ Icc 0 T, g s - g 0 ≤ ∫ u in (0:ℝ)..s, C*g u) (ht : 0 ≤ T) :
    g T ≤ g 0 * Real.exp (C*T) := by
  let v := fun s => -(g 0 + ∫ u in (0:ℝ)..s, C*g u)
  have a : Continuous (fun s => C*g s) := continuous_const.mul cg
  have d : ∀ s, HasDerivAt v (-(C*g s)) s := fun s =>
    ((intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable 0 s)
      a.aestronglyMeasurable.stronglyMeasurableAtFilter a.continuousAt).const_add (g 0)).fun_neg
  have b : Continuous v := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  have r : ∀ s ∈ Icc 0 T, v s ≤ -g s := fun s p => by unfold v; linarith [e _ p]
  have u := comparison b.continuousOn
    (show ContinuousOn (fun s => C*s) (Icc 0 T) by fun_prop)
    (mul_zero _) (fun s h => ⟨_,_,d s,(hasDerivAt_id' s).const_mul C,
      by linarith [mul_le_mul_of_nonneg_left (r s (Ioo_subset_Icc_self h)) hc]⟩)
    (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩)
  rw [show v 0 = -g 0 by simp [v]] at u
  linarith [r T ⟨ht,le_rfl⟩]

theorem energy_bound (R : Correction) (hX : H10 ≤ X) (h : Opposite X Y)
    (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K)
    {x : X × Y} {w : ℝ → X × Y} (d : Differential X Y P S K x w)
    {C : ℝ} (hc : 0 ≤ C) (hT : 0 ≤ T)
    (e : ∀ s ∈ Icc 0 T, ∀ u : X × Y, bill R S K s u 0 ≤ C * energy R S K s u) :
    energy R S K T (w T) ≤ energy R S K 0 x * Real.exp (C*T) := by
  obtain ⟨u,cu,du,a⟩ := extend_solution d
  have c := energy_cont R S K cu
  have l := bounded_gronwall c hc (fun t ht =>
    energy_integral R hX h hp hs hk du cu (continuous_const (y := (0:X)))
      (continuous_const.mul c) ht.1 (fun s hs => e s ⟨hs.1,hs.2.trans ht.2⟩ _)) hT
  rwa [du.1,a _ hT] at l

end Stagnation.All
