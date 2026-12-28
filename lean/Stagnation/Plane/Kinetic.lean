import Stagnation.Plane.WeakReg

/-! Differentiate the norm by pairing a difference with the sum of
the endpoint values. Only the solenoidal part of the primitive is used. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {t S σ ν ε : ℝ} {v w : ℝ → Field} {f : Plane → ℝ}

theorem weak_primitive {V G : ℝ → Field} (cv : ContinuousOn V (Ici 0))
    (cg : ContinuousOn G (Ici 0))
    (h : ∀ {Φ}, ∀ i : Nice Φ, divTest Φ → ∀ t > 0,
      HasDerivAt (fun s => ⟪asField i,V s⟫_ℝ) ⟪asField i,G t⟫_ℝ t) :
    ∃ W : ℝ → Field, (∀ t > 0, HasDerivAt W (G t) t) ∧
      ∀ t ≥ 0, ∀ a ∈ sol, ⟪a,V t⟫_ℝ = ⟪a,W t⟫_ℝ := by
  let g := fun t => G (max t 0)
  have c : Continuous g := cg.comp_continuous (continuous_id.max continuous_const)
    (fun _ => mem_Ici.mpr (le_max_right _ _))
  have e (t : ℝ) (ht : 0 ≤ t) : g t = G t := by simp [g,ht]
  let W := fun t => V 0 + ∫ r in (0:ℝ)..t, g r
  refine ⟨W,fun t ht => ?_,fun t ht a ha => ?_⟩
  · rw [← e t ht.le]
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add _
  rw [← sub_eq_zero,← inner_sub_right]
  apply annihilates_sol _ ha
  intro Φ p d
  have b : Continuous (fun s => ⟪asField p,g s⟫_ℝ) := continuous_const.inner c
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s => ⟪asField p,V s⟫_ℝ) (f' := fun s => ⟪asField p,g s⟫_ℝ) ht
    ((continuousOn_const.inner cv).mono Icc_subset_Ici_self) (fun s hs => by
      rw [e _ hs.1.le]; exact h p d s hs.1) (b.intervalIntegrable _ _)
  have k := (innerSL ℝ (asField p)).intervalIntegral_comp_comm (c.intervalIntegrable 0 t (μ := volume))
  simp only [innerSL_apply_apply] at k
  unfold W
  rw [inner_sub_right,inner_add_right,← k,j]; abel

theorem difference (s t : ℝ) {v w : ℝ → Field}
    (a : ∀ r ≥ 0, D (-r) (v r) ∈ sol)
    (e : ∀ r ≥ 0, ∀ z ∈ sol, ⟪z,D r (v r)⟫_ℝ = ⟪z,w r⟫_ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖v s‖^2-‖v t‖^2 =
      ⟪D (-s) (v s),w s-w t-(D s-D t) (v t)⟫_ℝ +
      ⟪D (-t) (v t),w s-w t-(D s-D t) (v s)⟫_ℝ := by
  have i (r : ℝ) (hr : 0 ≤ r) (x : Field) :
      ⟪D (-r) (v r),w s-w t-(D s-D t) x⟫_ℝ =
      ⟪D (-r) (v r),D s (v s)-D t (v t)-(D s-D t) x⟫_ℝ := by
    simp only [inner_sub_right,e _ hs _ (a _ hr),e _ ht _ (a _ hr)]
  rw [i s hs,i t ht,sub_apply,sub_apply]
  simp only [inner_sub_right,D_pair,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (v t) (v s)]
  ring

theorem apply_limit {L : Filter ℝ} {A : ℝ → EndF} {B : EndF} {x : ℝ → Field} {y : Field}
    (a : Tendsto A L (𝓝 B)) (b : Tendsto x L (𝓝 y)) :
    Tendsto (fun t => A t (x t)) L (𝓝 (B y)) :=
  ((show Continuous (fun p : EndF × Field => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).tendsto (B,y)).comp (a.prodMk_nhds b)

set_option maxHeartbeats 600000 in
theorem kinetic_deriv {v w : ℝ → Field} (cv : ContinuousOn v (Ici 0))
    (cw : ContinuousOn w (Ici 0)) (solv : ∀ r ≥ 0, D (-r) (v r) ∈ sol)
    (h : ∀ {Φ}, ∀ i : Nice Φ, divTest Φ → ∀ t > 0,
      HasDerivAt (fun s => ⟪asField i,D s (v s)⟫_ℝ) ⟪asField i,D t (w t)⟫_ℝ t)
    (ht : 0 < t) : HasDerivAt (fun s => ‖v s‖^2)
      (2*(⟪v t,w t⟫_ℝ-⟪v t,J (v t)⟫_ℝ)) t := by
  obtain ⟨u,d,e⟩ := weak_primitive (D_cont.continuousOn.clm_apply cv)
    (D_cont.continuousOn.clm_apply cw) h
  have dv := (cv.continuousAt (Ici_mem_nhds ht)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {t}ᶜ))
  have g := (D_cont.comp continuous_neg).continuousAt.tendsto
    (x := t) |>.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
  have i := (d _ ht).tendsto_slope
  have k := (D_deriv t).tendsto_slope
  have j := (apply_limit g dv).inner (𝕜 := ℝ) (i.sub (apply_limit k (tendsto_const_nhds (x := v t))))
  have l := (tendsto_const_nhds (x := D (-t) (v t))).inner (𝕜 := ℝ) (i.sub (apply_limit k dv))
  have z := j.add l
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,inner_sub_right,D_pair,
    ← two_mul] at z
  rw [hasDerivAt_iff_tendsto_slope]
  refine z.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht)] with s hs
  rw [slope_def_module,slope_def_module,slope_def_module,difference s t solv e hs ht.le]
  simp only [smul_apply,inner_sub_right,real_inner_smul_right,smul_eq_mul]
  ring

set_option maxHeartbeats 700000 in
theorem regular_energy {hs : 0 < S} (h : Weak hs σ ν v w)
    (cv : ContinuousOn v (Ici 0)) (cw : ContinuousOn w (Ici 0))
    (sv : ∀ r ≥ 0, D (-r) (v r) ∈ sol) (q : Smooth f) (p : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s => ‖reg ε f (v s)‖^2)
      (2*(⟪reg ε f (v t),rhs hs σ ν ε f t (v t) (w t)⟫_ℝ -
        ⟪reg ε f (v t),J (reg ε f (v t))⟫_ℝ)) t := by
  refine kinetic_deriv (v := fun s => reg ε f (v s))
    (w := fun s => rhs hs σ ν ε f s (v s) (w s)) ((reg_cont q ε).comp_continuousOn cv)
    (rhs_cont hs σ ν ε q cv cw) ?_ (fun i d t h' => weak_reg h cv cw q p i d h') ht
  intro s e
  rw [D,← reg_comm q ε]
  exact reg_sol q ε _ (sv s e)

end Stagnation.Cartesian
