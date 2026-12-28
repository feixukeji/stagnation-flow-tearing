import Stagnation.Strong
import Stagnation.Reconstruct

/-! Strong continuity and recovery of the physical potentials on a single
stretched wave. -/
open Set Filter Topology Tearing MeasureTheory
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave
variable {Z : Type*} [TopologicalSpace Z]
variable {S k P t : ℝ}

theorem stretch_cont {v : Z → H1R} {s : Z → ℝ} (cs : Continuous s) (cv : Continuous v) :
    Continuous (fun z => stretchL (Real.exp_pos (s z)) (v z)) := by
  have a := dil_joint cs (H1R.toL.continuous.comp cv)
  have b := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp cs)).smul
    (dil_joint cs (H1R.d.continuous.comp cv))
  have p : Continuous (fun z => (stretchL (Real.exp_pos (s z)) (v z)).val) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ LLn LLn).symm.continuous.comp (a.prodMk b)
  exact p.subtype_mk (fun z => (stretchL (Real.exp_pos (s z)) (v z)).property)

theorem coord_cont {u : Z → CField} (a : Continuous (fun z => coord (u z) 0))
    (b : Continuous (fun z => coord (u z) 1)) : Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have p := ((a.tendsto z).sub_const (coord (u z) 0)).norm.pow 2
  have q := ((b.tendsto z).sub_const (coord (u z) 1)).norm.pow 2
  have h := (p.add q).sqrt
  simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_zero] at h
  refine h.congr fun y => ?_
  have e : ∀ i, coord (u y - u z) i = coord (u y) i - coord (u z) i := by
    intro i
    apply Lp.ext
    filter_upwards [coord_ae (u y - u z) i, Lp.coeFn_sub (u y) (u z),
      Lp.coeFn_sub (coord (u y) i) (coord (u z) i), coord_ae (u y) i,coord_ae (u z) i]
      with x c d f g j
    rw [c,d,Pi.sub_apply,f,Pi.sub_apply,g,j]; rfl
  rw [← e,← e,← coord_sq,Real.sqrt_sq (norm_nonneg _)]

theorem curl_cont {u : Z → H1R} {s : Z → ℝ} (cs : Continuous s) (cu : Continuous u) :
    Continuous (fun z => curl (s z) (u z)) := by
  apply coord_cont
  · simp only [curl_fst]
    exact (Complex.continuous_ofReal.comp cs).smul (H1R.toL.continuous.comp cu)
  simp only [curl_snd]
  exact (continuous_const (y := Complex.I)).smul (H1R.d.continuous.comp cu)

theorem rec_cont (hs : 0 < S) (hk : 0 < k) {s : Z → ℝ} (cs : Continuous s)
    {u : Z → Blocks} (cu : Continuous u) :
    Continuous (fun z => reconstruct hs hk (s z) (u z)) := by
  have h : Continuous (fun z => κ S k (s z)) := by unfold κ K; fun_prop
  have c := blockPair.symm.continuous.comp cu
  have g := curl_cont h (stretch_cont cs c.snd)
  have a := curl_cont h ((continuous_const (y := Complex.I)).smul (stretch_cont cs c.fst))
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ CField CField).symm.continuous.comp (g.prodMk a)

theorem block_cont (hs : 0 < S) (hk : 0 < k) {v : Initial S k} {U : ℝ → State}
    (h : BlockSolution P hs hk v U) : ContinuousOn U (Ici 0) := by
  obtain ⟨y,a,b,e⟩ := h
  have cy : ContinuousOn y (Ici 0) := a.2.1.prodMk b.2.1
  have cc : Continuous (fun t : Ici (0:ℝ) => clock t.val) :=
    (continuous_iff_continuousAt.mpr (fun x => (clock_deriv x).continuousAt)).comp
      continuous_subtype_val
  have c := rec_cont hs hk (continuous_subtype_val (p := fun t : ℝ => t ∈ Ici 0))
    (cy.comp_continuous cc (fun t => clock_nonneg t.2))
  apply continuousOn_iff_continuous_restrict.mpr
  exact c.congr (fun t => (e t.val t.2).symm)

theorem g_recovered (hs : 0 < S) (hk : 0 < k) (t : ℝ) (z : Blocks) :
    g S k t (reconstruct hs hk t z) =ᵐ[volume] fun x =>
      H1R.toL (blockPair.symm z).2 (Real.exp t * x) := by
  let u := (blockPair.symm z).2
  let v := stretchL (Real.exp_pos t) u
  let b := κ S k t
  have p : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (κ_pos hs hk t).ne'
  have j := coord_ae (curl b v) 0
  rw [curl_fst] at j
  filter_upwards [j,Lp.coeFn_smul (b:ℂ) (H1R.toL v),D_ae (Real.exp_pos t) (H1R.toL u)]
    with x h l m
  change curl b v x 0 / b = _
  rw [← h,l,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ p]
  exact m

theorem a_recovered (hs : 0 < S) (hk : 0 < k) (t : ℝ) (z : Blocks) :
    a S k t (reconstruct hs hk t z) =ᵐ[volume] fun x =>
      H1R.toL (blockPair.symm z).1 (Real.exp t * x) := by
  let u := (blockPair.symm z).1
  let v := stretchL (Real.exp_pos t) u
  let b := κ S k t
  have p : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (κ_pos hs hk t).ne'
  have j := coord_ae (curl b (Complex.I • v)) 0
  rw [curl_fst,map_smul,smul_smul,mul_comm (b:ℂ)] at j
  filter_upwards [j,Lp.coeFn_smul (Complex.I*b:ℂ) (H1R.toL v),D_ae (Real.exp_pos t) (H1R.toL u)]
    with x h l m
  change curl b (Complex.I • v) x 0 / (Complex.I*b) = _
  rw [← h,l,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero p)]
  exact m

end Stagnation.Wave
