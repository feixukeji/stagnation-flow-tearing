import Stagnation.Plane.Estimate

/-! Physical uniqueness, without selecting time-continuous representatives
of the partial Fourier transform of an arbitrary weak solution. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {P S t ν ν' : ℝ} {v w : ℝ → Field}

theorem material_zero {hs : 0 < S} (n : 0 ≤ ν) (m : 0 ≤ ν')
    (a : Motion hs (-1) ν v w) (b : Motion hs 1 ν' w v)
    (z : v 0 = 0) (y : w 0 = 0) (ht : 0 ≤ t) : v t = 0 ∧ w t = 0 := by
  obtain ⟨f,q,hf⟩ := mollifier
  let M := ∫ x, f x
  have p : 0 < M := hf
  let C := 4*budget S f/M^2
  have c0 : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) (budget_nn hs f)) (sq_nonneg _)
  let e := fun s => ‖v s‖^2+‖w s‖^2
  have l : ∀ u ≥ 0, e u ≤ ∫ s in (0:ℝ)..u, C*e s := by
    intro u hu
    have g := (((reg_limit q (v u)).norm.pow 2).add ((reg_limit q (w u)).norm.pow 2))
    have j : ‖M • v u‖^2+‖M • w u‖^2 ≤
        ∫ s in (0:ℝ)..u, 4*budget S f*(‖v s‖^2+‖w s‖^2) := by
      refine le_of_tendsto g ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa only [z,y,reg_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero] using
        regular_integral n m a b q (mem_Ioi.mp hε) hu
    rw [norm_smul,norm_smul,Real.norm_of_nonneg p.le,mul_pow,mul_pow,← mul_add,
      intervalIntegral.integral_const_mul] at j
    unfold C
    rw [intervalIntegral.integral_const_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact j
  let g := fun s => e (max s 0)
  have ce : ContinuousOn e (Ici 0) := (a.1.norm.pow 2).add (b.1.norm.pow 2)
  have cg : Continuous g := ce.comp_continuous (continuous_id.max continuous_const)
    (fun s => mem_Ici.mpr (le_max_right _ _))
  have eq : ∀ s ≥ 0, g s = e s := fun s h => by simp [g,h]
  have g0 : g 0 = 0 := by simp [g,e,z,y]
  have h := Comoving.gronwall cg c0 (fun s u => by
    rw [g0,sub_zero,eq s u]
    refine (l s u).trans_eq (intervalIntegral.integral_congr ?_)
    intro r hr
    rw [uIcc_of_le u] at hr
    dsimp only
    rw [eq r hr.1]) ht
  rw [g0,zero_mul,eq t ht] at h
  unfold e at h
  have i : ‖v t‖ = 0 := by nlinarith [sq_nonneg ‖w t‖]
  have j : ‖w t‖ = 0 := by nlinarith [sq_nonneg ‖v t‖]
  exact ⟨norm_eq_zero.mp i,norm_eq_zero.mp j⟩

def V (U : ℝ → Data) (t : ℝ) : Field := (U t).fst.val
def B (U : ℝ → Data) (t : ℝ) : Field := (U t).snd.val

variable {U W : ℝ → Data} {u : Data}

theorem channels (h : Solves P S u U) :
    ContinuousOn (V U) (Ici 0) ∧ ContinuousOn (B U) (Ici 0) :=
  ⟨(sol.subtypeL.continuous.comp (WithLp.fstL 2 ℝ sol sol).continuous).comp_continuousOn h.2.1,
    (sol.subtypeL.continuous.comp (WithLp.sndL 2 ℝ sol sol).continuous).comp_continuousOn h.2.1⟩

theorem pair_sub (w v : Field) {Φ : Plane → Vec} (p : Nice Φ) :
    pair (w-v) Φ = pair w Φ - pair v Φ := by
  rw [pair_eq p,pair_eq p,pair_eq p,inner_sub_right]

theorem motion_pair (hs : 0 < S) (h : Solves P S u U) (g : Solves P S u W) :
    Motion hs (-1) (P/S) (carried (V U - V W)) (carried (B U - B W)) ∧
    Motion hs 1 (1/S) (carried (B U - B W)) (carried (V U - V W)) := by
  have cv := (channels h).1.sub (channels g).1
  have cb := (channels h).2.sub (channels g).2
  constructor
  · refine ⟨pull_cont continuousOn_id cv,fun r _ =>
      sol_pull (sol.sub_mem (U r).fst.2 (W r).fst.2) r,weak_of_fixed hs cv ?_⟩
    intro Φ p d t ht
    have a := (h.2.2 Φ p.1 p.2 t ht).1 d
    have b := (g.2.2 Φ p.1 p.2 t ht).1 d
    simp only [Pi.sub_apply,pair_sub _ _ p,pair_sub _ _ (p.st _ _),neg_neg,
      pair_sub _ _ (p.te _ _),V,B]
    exact (a.fun_sub b).congr_deriv (by ring)
  refine ⟨pull_cont continuousOn_id cb,fun r _ =>
    sol_pull (sol.sub_mem (U r).snd.2 (W r).snd.2) r,weak_of_fixed hs cb ?_⟩
  intro Φ p _ t ht
  have a := (h.2.2 Φ p.1 p.2 t ht).2
  have b := (g.2.2 Φ p.1 p.2 t ht).2
  simp only [Pi.sub_apply,pair_sub _ _ p,pair_sub _ _ (p.st _ _),pair_sub _ _ (p.te _ _),V,B]
  exact (a.fun_sub b).congr_deriv (by ring)

theorem unique (hp : 0 ≤ P) (hs : 0 < S) (h : Solves P S u U) (g : Solves P S u W)
    (ht : 0 ≤ t) : U t = W t := by
  obtain ⟨a,b⟩ := motion_pair hs h g
  have l : carried (V U - V W) 0 = 0 := by simp [carried,V,h.1,g.1]
  have m : carried (B U - B W) 0 = 0 := by simp [carried,B,h.1,g.1]
  obtain ⟨i,j⟩ := material_zero (div_nonneg hp hs.le) (div_nonneg one_pos.le hs.le) a b l m ht
  have e (v w : ℝ → Field) (h : carried (v-w) t = 0) : v t = w t := by
    apply sub_eq_zero.mp
    have q := pull_inv (-t) (v t-w t)
    rw [neg_neg,show pull t (v t-w t) = 0 from h,map_zero] at q
    exact q.symm
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ sol sol).injective
  exact Prod.ext (Subtype.ext (e _ _ i)) (Subtype.ext (e _ _ j))

end Stagnation.Cartesian
