import Stagnation.Parity
import Stagnation.Dependence

/-! Positive-frequency continuity for each parity, in material coordinates. -/
open Set Filter Topology Tearing Tearing.Par
noncomputable section
namespace Stagnation.Comoving
variable (X Y : Submodule ℂ H1) [CompleteSpace X] [CompleteSpace Y]
variable {S P T : ℝ}

abbrev Freq := Ioi (0:ℝ)

theorem perturb_joint (P : ℝ) (hS : 0 < S) :
    Continuous (Function.uncurry (fun k : Freq => perturb X Y P S k.val)) := by
  let s : Freq × ℝ → ℝ := Prod.snd
  let q : Freq × ℝ → ℝ := fun z => z.1.val
  have cs : Continuous s := continuous_snd
  have cq : Continuous q := continuous_subtype_val.comp continuous_fst
  have cc : Continuous (fun z => c S (q z) (s z)) := by unfold c; fun_prop
  have inv : Continuous (fun z => inverse Y (c S (q z) (s z))) :=
    continuous_iff_continuousAt.mpr fun z =>
      (inverse_cont Y (c_pos hS z.1.2 (s z))).comp
        (f := fun z => c S (q z) (s z)) cc.continuousAt
  have f : Continuous (fun z => force X Y S (q z) (s z)) := by
    unfold force
    exact (continuous_const.clm_comp (((field_time_cont.comp cs).clm_comp continuous_const).sub
      ((slope_time_cont.comp cs).clm_comp continuous_const))).add
      ((Complex.continuous_ofReal.comp cc).smul
        (continuous_const.clm_comp ((field_time_cont.comp cs).clm_comp continuous_const)))
  have z : Continuous (fun u => ((r (s u)^2 * (q u*r (s u)):ℝ):ℂ)) := by fun_prop
  have a : Continuous (fun z => aPart X Y S (q z) (s z)) := by
    unfold aPart
    exact Continuous.add (by fun_prop) (z.smul
      (((flux_cont X Y).comp cs).clm_comp continuous_const))
  have b : Continuous (fun z => gPart X Y P S (q z) (s z)) := by
    unfold gPart
    exact Continuous.add (by fun_prop) (inv.clm_comp (Continuous.sub (by fun_prop)
      (z.smul (f.clm_comp continuous_const))))
  exact (ContinuousLinearMap.prodL ℂ).continuous.comp (a.prodMk b)

/-- Initial potentials to the whole continuous solution in 0 ≤ τ ≤ T. -/
def solution (P : ℝ) (hs : 0 < S) (ht : 0 < T) (k : Freq) :
    X × Y →L[ℂ] Cc T (X × Y) :=
  (diagonal X Y P).finite (perturb X Y P S k.val) (perturb_cont X Y P hs k.2) ht

theorem solution_cont (P : ℝ) (hs : 0 < S) (ht : 0 < T) :
    Continuous (solution X Y P hs ht) :=
  (diagonal X Y P).finite_cont ht (fun k : Freq => perturb X Y P S k.val)
    (fun k => perturb_cont X Y P hs k.2) (perturb_joint X Y P hs)

theorem solution_spec (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 < T) (k : Freq)
    (x : X × Y) (u : ℝ → X × Y) (hu : Differential X Y P S k x u) (t : Icc (0:ℝ) T) :
    solution X Y P hs ht k x t = u t := by
  have m := (differential_iff_mild X Y hp hs k.2 x u).mp hu
  have e := (diagonal X Y P).restrict_unique _ (perturb_cont X Y P hs k.2) ht
    (m.2.1.mono Icc_subset_Ici_self) (fun s h => m.2.2 s h.1) t t.2
  rw [ext_eq ht _ t.2] at e
  exact e.symm

theorem frequency_band (P : ℝ) (hs : 0 < S) (ht : 0 < T) (x : X × Y) (t : Icc (0:ℝ) T)
    (k : Freq) {d : ℝ} (h : d < ‖solution X Y P hs ht k x t‖) :
    ∀ᶠ j in 𝓝 k, d < ‖solution X Y P hs ht j x t‖ := by
  have e : Continuous (fun j => solution X Y P hs ht j x t) :=
    (ContinuousMap.evalCLM ℂ t).continuous.comp
      ((solution_cont X Y P hs ht).clm_apply continuous_const)
  exact e.norm.continuousAt.eventually (lt_mem_nhds h)

end Stagnation.Comoving
