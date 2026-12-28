import Stagnation.Plane.Visible

open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace
open Stagnation.Slices
noncomputable section
namespace Stagnation
open Cartesian

theorem solves_of_fourier {P S : ℝ} {hs : 0 < S} {u : Data} {v : ℝ → Data}
    (h : FourierSolves P hs u v) : Solves P S u v := by
  obtain ⟨z,c,w,p,q⟩ := h
  have m : ∀ᵐ k ∂μp, Mode P S k (w k) := by
    filter_upwards [ae_μp_pos,p] with k hk a
    obtain ⟨x,_,e⟩ := a
    exact ⟨hs,hk,x,e⟩
  have cw : ∀ᵐ k ∂μp, ContinuousOn (w k) (Ici 0) := by
    filter_upwards [p] with k a
    obtain ⟨_,_,d⟩ := a
    exact d.2.1
  have a : RepresentsField hs (fun t => (v t).fst.val) (fun k t => (w k t).fst) := by
    refine ⟨(sol.subtypeL.continuous.comp (WithLp.fstL 2 ℝ sol sol).continuous).comp_continuousOn c,
      cw.mono (fun _ d => (WithLp.fstL 2 ℂ Wave.CField Wave.CField).continuous.comp_continuousOn d),
      fun t ht => ?_⟩
    have i := first_ae (transform hs t (includeData (v t)))
    rw [show Slices.first (transform hs t (includeData (v t))) = _ from
      congrArg Prod.fst (split_transform hs t (includeData (v t)))] at i
    filter_upwards [q t ht,i] with k e j
    exact (congrArg WithLp.fst e).trans j.symm
  have b : RepresentsField hs (fun t => (v t).snd.val) (fun k t => (w k t).snd) := by
    refine ⟨(sol.subtypeL.continuous.comp (WithLp.sndL 2 ℝ sol sol).continuous).comp_continuousOn c,
      cw.mono (fun _ d => (WithLp.sndL 2 ℂ Wave.CField Wave.CField).continuous.comp_continuousOn d),
      fun t ht => ?_⟩
    have i := second_ae (transform hs t (includeData (v t)))
    rw [show second (transform hs t (includeData (v t))) = _ from
      congrArg Prod.snd (split_transform hs t (includeData (v t)))] at i
    filter_upwards [q t ht,i] with k e j
    exact (congrArg WithLp.snd e).trans j.symm
  refine ⟨z,c,fun Φ f g t ht => ?_⟩
  have e : Nice Φ := ⟨f,g⟩
  exact ⟨fun d => deriv_pair hs a b e (e.st _ _) (e.te _ _)
    (m.mono fun _ j _ r => j.momentum e d r) ht,
    deriv_pair hs b a e (e.st _ _) (e.te _ _)
      (m.mono fun _ j _ r => j.induction e r) ht⟩

end Stagnation
