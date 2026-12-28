import Tearing.SupC

/-! Comparison for the growing mode and the positive subspace (§6).
Use a = |α|² and e = E(Y)/d throughout, including at their zeros.
This gives a barrier without differentiation of a quotient or a square root. -/
open Set
noncomputable section
namespace Stagnation

private theorem increasing {T : ℝ} {u : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 T))
    (h : ∀ t ∈ Ioo 0 T, ∃ v ≥ 0, HasDerivAt u v t) :
    MonotoneOn u (Icc 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · rw [interior_Icc]
    intro t ht
    obtain ⟨v,_,e⟩ := h t ht
    exact e.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro t ht
  obtain ⟨v,b,e⟩ := h t ht
  rwa [e.deriv]

theorem comparison {T : ℝ} {u F : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 T))
    (hf : ContinuousOn F (Icc 0 T)) (h0 : F 0 = 0)
    (h : ∀ t ∈ Ioo 0 T, ∃ v f, HasDerivAt u v t ∧ HasDerivAt F f t ∧ f*u t ≤ v)
    {t : ℝ} (ht : t ∈ Icc 0 T) : u 0 * Real.exp (F t) ≤ u t := by
  have m : MonotoneOn (fun t => u t * Real.exp (-F t)) (Icc 0 T) := by
    refine increasing (hc.mul (Real.continuous_exp.comp_continuousOn hf.neg)) fun r hr => ?_
    obtain ⟨v,f,hv,hd,he⟩ := h r hr
    refine ⟨_,?_,hv.fun_mul hd.neg.exp⟩
    simp only [Pi.neg_apply]
    linarith [mul_nonneg (sub_nonneg.mpr he) (Real.exp_pos (-F r)).le]
  have z := m (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1
  simpa only [h0,neg_zero,Real.exp_zero,mul_one,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)] using z

/-- The primitive F includes the factor 2 because a is squared amplitude. -/
structure SplitEnergy (T C : ℝ) (F a e : ℝ → ℝ) : Prop where
  C0 : 0 ≤ C
  base : F 0 = 0
  cf : ContinuousOn F (Icc 0 T)
  ca : ContinuousOn a (Icc 0 T)
  ce : ContinuousOn e (Icc 0 T)
  pos : ∀ t ∈ Icc 0 T, 0 ≤ a t ∧ 0 ≤ e t
  diff : ∀ t ∈ Ioo 0 T, ∃ s A E : ℝ,
    HasDerivAt F s t ∧ HasDerivAt a A t ∧ HasDerivAt e E t ∧
    |A - s*a t| ≤ C*(a t+e t) ∧ E ≤ C*(a t+e t)

namespace SplitEnergy
variable {T C M σ t : ℝ} {F a e : ℝ → ℝ} (h : SplitEnergy T C F a e)
include h

theorem upper (hs : ∀ x ∈ Ioo 0 T, 0 ≤ deriv F x) (ht : t ∈ Icc 0 T) :
    a t + e t ≤ (a 0 + e 0) * Real.exp (F t + 2*C*t) := by
  have c : ContinuousOn (fun x => -(a x + e x)) (Icc 0 T) := (h.ca.add h.ce).neg
  have d : ContinuousOn (fun x => F x + 2*C*x) (Icc 0 T) :=
    h.cf.add (continuousOn_const.mul continuousOn_id)
  suffices -(a 0+e 0)*Real.exp (F t + 2*C*t) ≤ -(a t+e t) by linarith
  refine comparison c d (by simp [h.base]) (fun x hx => ?_) ht
  obtain ⟨s,A,E,f,p,q,b,k⟩ := h.diff x hx
  have st := hs x hx
  rw [f.deriv] at st
  refine ⟨_,_,(p.fun_add q).fun_neg,f.fun_add ((hasDerivAt_id' x).const_mul (2*C)),?_⟩
  linarith [(abs_le.mp b).2,mul_nonneg st (h.pos x (Ioo_subset_Icc_self hx)).2]

/-- Invariance of e ≤ M a, by an integrating factor applied to M a - e. -/
theorem invariant (hm : 0 ≤ M) (h0 : e 0 ≤ M*a 0)
    (hs : ∀ x ∈ Ioo 0 T, C*(1+M)^2 ≤ deriv F x * M) (ht : t ∈ Icc 0 T) :
    e t ≤ M*a t := by
  let u := fun x => M*a x - e x
  let f := fun x => C*(1+M)*x
  have c : ContinuousOn u (Icc 0 T) := (continuousOn_const.mul h.ca).sub h.ce
  have d : ContinuousOn f (Icc 0 T) := continuousOn_const.mul continuousOn_id
  suffices u 0 * Real.exp (f t) ≤ u t from
    sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr h0) (Real.exp_pos _).le).trans this)
  refine comparison c d (by simp [f]) (fun x hx => ?_) ht
  obtain ⟨s,A,E,hf,p,q,b,k⟩ := h.diff x hx
  have st := hs x hx
  rw [hf.deriv] at st
  refine ⟨_,_,((p.const_mul M).fun_sub q),(hasDerivAt_id' x).const_mul (C*(1+M)),?_⟩
  unfold u
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp b).1 hm,
    mul_le_mul_of_nonneg_right st (h.pos x (Ioo_subset_Icc_self hx)).1]

theorem lower (hm : 0 ≤ M) (h0 : e 0 ≤ M*a 0)
    (hs : ∀ x ∈ Ioo 0 T, C*(1+M)^2 ≤ deriv F x * M) (ht : t ∈ Icc 0 T) :
    a 0 * Real.exp (F t - C*(1+M)*t) ≤ a t := by
  have d : ContinuousOn (fun x => F x - C*(1+M)*x) (Icc 0 T) :=
    h.cf.sub (continuousOn_const.mul continuousOn_id)
  refine comparison h.ca d (by simp [h.base]) (fun x hx => ?_) ht
  obtain ⟨s,A,E,f,p,q,b,k⟩ := h.diff x hx
  refine ⟨_,_,p,f.fun_sub ((hasDerivAt_id' x).const_mul (C*(1+M))),?_⟩
  have z := h.invariant hm h0 hs (Ioo_subset_Icc_self hx)
  linarith [(abs_le.mp b).1, mul_le_mul_of_nonneg_left z h.C0]

/-- Exponential alignment of the complementary energy. The comparison uses
the already invariant cone and the time-dependent barrier z(t) a(t). -/
theorem alignment (hm : 0 ≤ M) (h0 : e 0 ≤ M*a 0)
    (hs : ∀ x ∈ Ioo 0 T, C*(1+M)^2 ≤ deriv F x * M)
    (hp : 0 < σ) (hs' : ∀ x ∈ Ioo 0 T, σ + C*(1+M) ≤ deriv F x)
    (ht : t ∈ Icc 0 T) :
    e t ≤ (M * Real.exp (-σ*t) + C*(1+M)/σ) * a t := by
  have hc := h.C0
  let z := fun x => M * Real.exp (-σ*x) + C*(1+M)/σ
  let u := fun x => z x * a x - e x
  have cz : Continuous z := by unfold z; fun_prop
  have cu : ContinuousOn u (Icc 0 T) := (cz.continuousOn.mul h.ca).sub h.ce
  have inc : MonotoneOn u (Icc 0 T) := by
    apply increasing cu
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    obtain ⟨s,A,E,f,p,q,b,k⟩ := h.diff x hx
    have st := hs' x hx
    rw [f.deriv] at st
    have w := h.invariant hm h0 hs hx'
    have w' := mul_le_mul_of_nonneg_left w hc
    have ll : σ*a x ≤ A := by
      linarith [mul_le_mul_of_nonneg_right st (h.pos _ hx').1,(abs_le.mp b).1]
    have up : E ≤ C*(1+M)*a x := by linarith
    have dz : HasDerivAt z (M * Real.exp (-σ*x)*(-σ)) x :=
      (((((hasDerivAt_id' x).const_mul (-σ)).exp).const_mul M).add_const _).congr_deriv
        (by ring)
    refine ⟨_,?_,(dz.fun_mul p).fun_sub q⟩
    have zp : 0 ≤ z x := by unfold z; positivity
    have eq : M*Real.exp (-σ*x)*(-σ) + z x*σ = C*(1+M) := by
      unfold z; field_simp; ring
    linarith [mul_le_mul_of_nonneg_left ll zp,congrArg (fun y => y * a x) eq]
  have a0 := (h.pos 0 ⟨le_rfl,ht.1.trans ht.2⟩).1
  have u0 : 0 ≤ u 0 := by
    simp only [u,z,mul_zero,Real.exp_zero,mul_one]
    linarith [show 0 ≤ C*(1+M)/σ * a 0 by positivity]
  exact sub_nonneg.mp (u0.trans (inc ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1))
end SplitEnergy
end Stagnation
