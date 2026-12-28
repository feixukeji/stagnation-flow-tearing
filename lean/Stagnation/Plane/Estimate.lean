import Stagnation.Plane.Kinetic

/-! The cancellation is exact in the differentiated transport term.
All remaining terms are bounded by the original physical energy with
a constant independent of regularization scale. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {S t σ ν ε : ℝ} {f : Plane → ℝ}

def power (hs : 0 < S) (σ ν ε : ℝ) (f : Plane → ℝ) (t : ℝ) (v w : Field) :=
  ⟪reg ε f v,rhs hs σ ν ε f t v w⟫_ℝ - ⟪reg ε f v,J (reg ε f v)⟫_ℝ

def budget (S : ℝ) (f : Plane → ℝ) := ‖J‖*(massK f)^2 +
  massK f*(firstK (dy f)*shear S) + massK f*(massK f*(‖H‖*shear S))

theorem budget_nn (hs : 0 < S) (f : Plane → ℝ) : 0 ≤ budget S f := by
  have := massK_nn f; have := firstK_nn (dy f); have := shear_pos hs
  unfold budget; positivity

theorem work_le {v w a b : Field} {C D z : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ha : ‖a‖ ≤ C*‖v‖) (hb : ‖b‖ ≤ D*‖w‖) (hz : |z| ≤ 1) :
    z*⟪a,b⟫_ℝ ≤ C*D*(‖v‖^2+‖w‖^2) := by
  have h := (norm_inner_le_norm (𝕜 := ℝ) a b).trans
    (mul_le_mul ha hb (norm_nonneg _) (by positivity))
  refine (le_abs_self _).trans ?_
  rw [abs_mul,← Real.norm_eq_abs (⟪a,b⟫_ℝ)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hz).trans (h.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (show ‖v‖*‖w‖ ≤ ‖v‖^2+‖w‖^2 by
    nlinarith [sq_nonneg (‖v‖-‖w‖)]) (mul_nonneg hc hd)]

theorem self_le (h : Smooth f) (v w : Field) (ε : ℝ) (a : |σ| ≤ 1) :
    σ*⟪reg ε f v,J (reg ε f v)⟫_ℝ ≤ ‖J‖*(massK f)^2*(‖v‖^2+‖w‖^2) := by
  have q := massK_nn f
  have b := (norm_inner_le_norm (𝕜 := ℝ) (reg ε f v) (J (reg ε f v))).trans
    (mul_le_mul_of_nonneg_left (J.le_opNorm _) (norm_nonneg _))
  refine (le_abs_self _).trans ?_
  rw [abs_mul,← Real.norm_eq_abs (⟪_,_⟫_ℝ)]
  refine (mul_le_of_le_one_left (norm_nonneg _) a).trans (b.trans ?_)
  have e : ‖reg ε f v‖ ≤ massK f*‖v‖ := reg_bound h ε v
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) e 2) (norm_nonneg J),
    show 0 ≤ ‖J‖*massK f^2*‖w‖^2 by positivity]

theorem source_le (hs : 0 < S) (h : Smooth f) (v w : Field) (t ε : ℝ) (a : |σ| ≤ 1) :
    -σ*⟪reg ε f v,reg ε f (H ((gradient hs).atTime t w))⟫_ℝ ≤
      massK f*(massK f*(‖H‖*shear S))*(‖v‖^2+‖w‖^2) := by
  have p := shear_pos hs
  have q := massK_nn f
  refine work_le q (by positivity) (reg_bound h _ _) ?_ (by rwa [abs_neg])
  refine (reg_bound h _ _).trans ?_
  rw [mul_assoc (massK f),mul_assoc ‖H‖]
  exact mul_le_mul_of_nonneg_left ((H.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((gradient hs).bound _ w) (norm_nonneg _))) q

theorem one_power (hs : 0 < S) (h : Smooth f) (p : 0 < ε)
    (ht : 0 ≤ t) (a : |σ| ≤ 1) (n : 0 ≤ ν) (v w : Field) :
    power hs σ ν ε f t v w ≤ budget S f*(‖v‖^2+‖w‖^2) +
      Real.exp (-t)*⟪reg ε f v,(background S).atTime t (rd ε f (0,1) w)⟫_ℝ := by
  have shear0 := shear_pos hs
  have first0 := firstK_nn (dy f)
  have u := work_le (massK_nn f) (mul_nonneg first0 shear0.le) (reg_bound h ε v)
    (rd_error h p hs ht w) (show |Real.exp (-t)| ≤ 1 by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]; exact neg_nonpos.mpr ht)
  rw [inner_sub_right] at u
  have i := self_le h v w ε a
  have j := source_le hs h v w t ε a
  have k := mul_nonpos_of_nonneg_of_nonpos n (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Real.exp t)) (diffusion_sign h p (1,0) v))
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Real.exp (-t))) (diffusion_sign h p (0,1) v)))
  simp only [power,rhs,budget,inner_add_right,real_inner_smul_right]
  unfold massK at *
  linarith only [i,j,k,u]

theorem two_power (hs : 0 < S) (h : Smooth f) (p : 0 < ε) (ht : 0 ≤ t)
    {ν' : ℝ} (n : 0 ≤ ν) (m : 0 ≤ ν') (v w : Field) :
    2*power hs (-1) ν ε f t v w + 2*power hs 1 ν' ε f t w v ≤
      4*budget S f*(‖v‖^2+‖w‖^2) := by
  have i := one_power hs h p ht (by norm_num : |(-1:ℝ)| ≤ 1) n v w
  have j := one_power hs h p ht (by norm_num : |(1:ℝ)| ≤ 1) m w v
  linarith only [i,j,congrArg (Real.exp (-t)*·) (magnetic_sum h p S t v w)]

def Motion (hs : 0 < S) (σ ν : ℝ) (v w : ℝ → Field) : Prop :=
  ContinuousOn v (Ici 0) ∧ (∀ r ≥ 0, D (-r) (v r) ∈ sol) ∧ Weak hs σ ν v w

variable {v w : ℝ → Field}

theorem regular_integral {hs : 0 < S} {ν' : ℝ} (n : 0 ≤ ν) (m : 0 ≤ ν')
    (a : Motion hs (-1) ν v w) (b : Motion hs 1 ν' w v)
    (q : Smooth f) (p : 0 < ε) (ht : 0 ≤ t) :
    (‖reg ε f (v t)‖^2+‖reg ε f (w t)‖^2) - (‖reg ε f (v 0)‖^2+‖reg ε f (w 0)‖^2) ≤
      ∫ s in (0:ℝ)..t, 4*budget S f*(‖v s‖^2+‖w s‖^2) := by
  let z := fun u : ℝ => max u 0
  have cz : Continuous z := continuous_id.max continuous_const
  have j (u : ℝ) (hu : 0 ≤ u) : z u = u := max_eq_left hu
  have f0 : ∀ u, z u ∈ Ici 0 := fun u => mem_Ici.mpr (le_max_right u 0)
  have i := a.1.comp_continuous cz f0
  have l := b.1.comp_continuous cz f0
  let g := fun s => ‖reg ε f (v (z s))‖^2 + ‖reg ε f (w (z s))‖^2
  let r := fun s => 4*budget S f*(‖v (z s)‖^2+‖w (z s)‖^2)
  have cg : Continuous g := (((reg_cont q ε).comp i).norm.pow 2).add
    (((reg_cont q ε).comp l).norm.pow 2)
  have cr : Continuous r := continuous_const.mul ((i.norm.pow 2).add (l.norm.pow 2))
  have y := Comoving.integrate_upper cg cr (fun s h => by
    have e := (regular_energy a.2.2 a.1 b.1 a.2.1 q p h).fun_add
      (regular_energy b.2.2 b.1 a.1 b.2.1 q p h)
    rw [show r s = _ from congrArg (fun x => 4*budget S f*(‖v x‖^2+‖w x‖^2)) (j s h.le)]
    refine ⟨_,two_power hs q p h.le n m (v s) (w s),e.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ici_mem_nhds h] with u hu
    simp only [g,j u hu]) ht
  simp only [g,j t ht,j 0 le_rfl] at y
  refine y.trans_eq (intervalIntegral.integral_congr ?_)
  intro s h
  rw [uIcc_of_le ht] at h
  unfold r; rw [j s h.1]

end Stagnation.Cartesian
