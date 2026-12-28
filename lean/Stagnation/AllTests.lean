import Stagnation.Extension
open Set Filter Topology MeasureTheory Tearing
open scoped InnerProductSpace ComplexConjugate
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave
variable {P S k : ℝ} {v : Initial S k} {U : ℝ → State} {y : ℝ → H1R × H1R}
variable {hs : 0 < S} {hk : 0 < k}

def cutoffPath (y : ℝ → H1R × H1R) (t : ℝ) := y (max t 0)
theorem cutoff_cont (hy : ContinuousOn y (Ici 0)) : Continuous (cutoffPath y) :=
  hy.comp_continuous (continuous_id.max continuous_const) fun _ => mem_Ici.mpr (le_max_right _ _)
theorem cutoff_eq (y : ℝ → H1R × H1R) {t : ℝ} (ht : 0 ≤ t) :
    cutoffPath y t = y t := by rw [cutoffPath, max_eq_left ht]

theorem all_flux (h : Solves P S k v U) (e : Spatial S k U y hs hk) (w : H1R)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ip0 w (y s).1) (rhsA S k t (y t) w) t := by
  let f := fun (u : H1R) s => ip0 u (cutoffPath y s).1
  let g := fun (u : H1R) s => rhsA S k s (cutoffPath y s) u
  have cy := (cutoff_cont e.1).comp (show Continuous (fun p : H1R × ℝ => p.2) from continuous_snd)
  have cu : Continuous (fun p : H1R × ℝ => p.1) := continuous_fst
  have cs : Continuous (fun p : H1R × ℝ => p.2) := continuous_snd
  have cf : Continuous f.uncurry := pair_cont cu cy.fst
  have cg : Continuous g.uncurry :=
    (full_lap_cont S k cs cu cy.fst).neg.add
      ((show Continuous (fun z : H1R × ℝ => (K k z.2:ℂ)) by unfold K; fun_prop).mul
        (full_mag_cont (clock_cont.comp cs) cu cy.snd))
  have d : ∀ u ∈ testSet false, ∀ s > 0, HasDerivAt (f u) (g u s) s := by
    rintro _ ⟨ψ,p,rfl⟩ s a
    change HasDerivAt (f (probe p 0)) (rhsA S k s (cutoffPath y s) (probe p 0)) s
    rw [cutoff_eq y a.le]
    refine ((fixed_flux h e p a.le).hasDerivAt (Ici_mem_nhds a)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds a] with u b
    simp only [f,cutoff_eq y b.le]
  have r := extend_space (dense_tests false) cf cg d w t ht
  unfold g at r
  rw [cutoff_eq y ht.le] at r
  refine r.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s a
  simp only [f,cutoff_eq y a.le]

theorem all_momentum (h : Solves P S k v U) (e : Spatial S k U y hs hk) (w : H1R)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => physicalLap S k s (refTest w) (y s).2)
      (rhsG P S k t (y t) (refTest w) (refDual (c S k (clock t)) w)) t := by
  let f := fun (u : H1R) s => physicalLap S k s (refTest u) (cutoffPath y s).2
  let g := fun (u : H1R) s => rhsG P S k s (cutoffPath y s) (refTest u)
    (refDual (c S k (clock s)) u)
  have cu : Continuous (fun p : H1R × ℝ => p.1) := continuous_fst
  have cs : Continuous (fun p : H1R × ℝ => p.2) := continuous_snd
  have cy := (cutoff_cont e.1).comp cs
  have a := ref_cont.comp cu
  have b : Continuous (fun p : H1R × ℝ => refDual (c S k (clock p.2)) p.1) :=
    cu.add ((((Complex.continuous_ofReal.comp ((c_cont S k).comp (clock_cont.comp cs)))).sub
      continuous_const).smul a)
  have cf : Continuous f.uncurry := full_lap_cont S k cs a cy.snd
  have cg : Continuous g.uncurry :=
    ((show Continuous (fun p : H1R × ℝ => -(P:ℂ)*Real.exp (2*p.2)) by fun_prop).mul
      (full_lap_cont S k cs b cy.snd)).sub
      ((show Continuous (fun p : H1R × ℝ => (K k p.2:ℂ)*Real.exp (2*p.2)) by
        unfold K; fun_prop).mul (full_stress_cont S k (clock_cont.comp cs) a cy.fst))
  have d : ∀ u ∈ testSet true, ∀ s > 0, HasDerivAt (f u) (g u s) s := by
    rintro _ ⟨ψ,p,rfl⟩ s a
    have q := ref_dual (c S k (clock s)) (probe (p.lap 1) 0)
    simp only [ref_probe p] at q
    have m := fixed_vort h e p a.le _ q
    simp only [f,g,if_true,ref_probe p,cutoff_eq y a.le]
    refine (m.hasDerivAt (Ici_mem_nhds a)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds a] with u b
    simp only [cutoff_eq y b.le]
  have r := extend_space (dense_tests true) cf cg d w t ht
  unfold g at r
  rw [cutoff_eq y ht.le] at r
  refine r.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s a
  simp only [f,cutoff_eq y a.le]

end Stagnation.Wave
