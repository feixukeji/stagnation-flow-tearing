import Stagnation.Eulerian

/-! Lifting an arbitrary solenoidal Eulerian wave trajectory to a continuous
pair of full-line potentials in the spatial material coordinate. -/
open Set MeasureTheory Filter Topology Tearing
open scoped InnerProductSpace
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

theorem coord_continuous (i : Fin 2) : Continuous (fun u : CField => coord u i) := by
  apply Metric.continuous_iff.mpr
  intro a ε p
  refine ⟨ε,p, fun b h => lt_of_le_of_lt ?_ h⟩
  rw [dist_eq_norm,dist_eq_norm]
  have d : coord (b-a) i = coord b i - coord a i := by
    have z := coord_add (b-a) a i
    rw [sub_add_cancel] at z
    exact eq_sub_of_add_eq z.symm
  rw [← d]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [coord_sq (b-a)]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem continuous_pair {u : ℝ → H1R} (a : Continuous (fun t => H1R.toL (u t)))
    (b : Continuous (fun t => H1R.d (u t))) : Continuous u := by
  have c : Continuous (fun t => (u t).val) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ LLn LLn).symm.continuous.comp (a.prodMk b)
  exact c.subtype_mk (fun t => (u t).2)

theorem unscale (t : ℝ) (u : H1R) :
    stretchL (Real.exp_pos t) (stretchL (Real.exp_pos (-t)) u) = u := by
  apply H1R.toL_injective
  apply Lp.ext
  let g := H1R.toL u
  let h := Real.exp_pos t
  let l := Real.exp_pos (-t)
  change (D h (D l g) : ℝ → ℂ) =ᵐ[volume] g
  filter_upwards [D_ae h (D l g),dilate_ae h (D_ae l g)] with x a b
  rw [a,b,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

variable {P S k : ℝ} {v : Initial S k} {U : ℝ → State}

theorem continuous_potential_on (hs : 0 < S) (hk : 0 < k)
    {f : ℝ → CField} (cf : ContinuousOn f (Ici 0))
    (w : ℝ → H1R) (h : ∀ t ≥ 0, f t = curl (κ S k t) (w t)) :
    ContinuousOn w (Ici 0) := by
  have c : ContinuousOn (fun t => H1R.toL (w t)) (Ici 0) := by
    have a : Continuous (fun t => (κ S k t:ℂ)) := by unfold κ K; fun_prop
    have b := (a.inv₀ (fun t => Complex.ofReal_ne_zero.mpr (κ_pos hs hk t).ne')).continuousOn.smul
      ((coord_continuous 0).comp_continuousOn cf)
    refine b.congr (fun t ht => ?_)
    change H1R.toL (w t) = (κ S k t:ℂ)⁻¹ • coord (f t) 0
    simp only [Pi.smul_apply,Function.comp_apply,h t ht,curl_fst,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (κ_pos hs hk t).ne')]
  have d : ContinuousOn (fun t => H1R.d (w t)) (Ici 0) := by
    have a := (continuous_const (y := Complex.I⁻¹)).continuousOn.smul
      ((coord_continuous 1).comp_continuousOn cf)
    refine a.congr (fun t ht => ?_)
    change H1R.d (w t) = Complex.I⁻¹ • coord (f t) 1
    simp only [Pi.smul_apply,Function.comp_apply,h t ht,curl_snd,inv_smul_smul₀ Complex.I_ne_zero]
  have e : ContinuousOn (fun t => (w t).val) (Ici 0) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ LLn LLn).symm.continuous.comp_continuousOn (c.prodMk d)
  exact continuousOn_iff_continuous_restrict.mpr (e.restrict.subtype_mk (fun t => (w t).2))

def liftAt (hs : 0 < S) (hk : 0 < k) (h : Solves P S k v U) (t : ℝ) (ht : 0 ≤ t) :
    Pair (κ S k t) :=
  WithLp.toLp 2 (⟨(U t).fst,(h.2.2 t ht).1⟩,⟨(U t).snd,(h.2.2 t ht).2.1⟩)

def liftPair (hs : 0 < S) (hk : 0 < k) (h : Solves P S k v U) (t : ℝ) : H1R × H1R :=
  if ht : 0 ≤ t then (potentialPair (κ_pos hs hk t)).symm (liftAt hs hk h t ht) else 0

theorem liftPair_eq (hs : 0 < S) (hk : 0 < k) (h : Solves P S k v U) (t : ℝ) (ht : 0 ≤ t) :
    fields (κ_pos hs hk t) (liftPair hs hk h t) = U t := by
  rw [liftPair,dif_pos ht]
  change asFields _ (potentialPair _ ((potentialPair _).symm _)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem liftPair_cont (hs : 0 < S) (hk : 0 < k) (h : Solves P S k v U) :
    ContinuousOn (liftPair hs hk h) (Ici 0) := by
  let w := liftPair hs hk h
  have g : ContinuousOn (fun t => (w t).2) (Ici 0) :=
    continuous_potential_on hs hk ((WithLp.fstL 2 ℂ CField CField).continuous.comp_continuousOn h.2.1)
      _ (fun t ht => congrArg WithLp.fst (liftPair_eq hs hk h t ht).symm)
  have a : ContinuousOn (fun t => phase (w t).1) (Ici 0) :=
    continuous_potential_on hs hk ((WithLp.sndL 2 ℂ CField CField).continuous.comp_continuousOn h.2.1)
      _ (fun t ht => congrArg WithLp.snd (liftPair_eq hs hk h t ht).symm)
  have b : ContinuousOn (fun t => (w t).1) (Ici 0) :=
    (phase.symm.continuous.comp_continuousOn a).congr (fun _ _ => (phase.symm_apply_apply _).symm)
  exact b.prodMk g

def Spatial (S k : ℝ) (U : ℝ → State) (w : ℝ → H1R × H1R) (hs : 0 < S) (hk : 0 < k) :=
  ContinuousOn w (Ici 0) ∧ ∀ t ≥ 0, U t = reconstruct hs hk t (blockPair (w t))

theorem spatial_lift (hs : 0 < S) (hk : 0 < k) (h : Solves P S k v U) :
    ∃ w, Spatial S k U w hs hk ∧ blockPair (w 0) = toBlocks (κ_pos hs hk 0) v := by
  let f := liftPair hs hk h
  let w : ℝ → H1R × H1R := fun t =>
    (stretchL (Real.exp_pos (-t)) (f t).1,stretchL (Real.exp_pos (-t)) (f t).2)
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · have a := (liftPair_cont hs hk h).restrict
    have b := (continuous_subtype_val (p := fun x : ℝ => x ∈ Ici 0)).neg
    exact continuousOn_iff_continuous_restrict.mpr
      ((stretch_cont b a.fst).prodMk (stretch_cont b a.snd))
  · intro t ht
    rw [← liftPair_eq hs hk h t ht]
    simp only [reconstruct,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    change fields _ (f t) = fields _ (stretchL (Real.exp_pos t) (w t).1,
      stretchL (Real.exp_pos t) (w t).2)
    simp only [w,unscale]
  have id : ∀ a : ℝ, ∀ p : 0 < a, a = 1 → ∀ u, stretchL p u = u := by
    rintro _ _ rfl; exact stretch_one
  have zero : w 0 = f 0 := by simp only [w,id _ (Real.exp_pos (-0)) (by simp)]
  have e : liftAt hs hk h 0 le_rfl = v := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).injective
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg WithLp.fst h.1
    exact congrArg WithLp.snd h.1
  rw [zero]
  unfold f liftPair
  rw [dif_pos le_rfl,e]
  rfl

end Stagnation.Wave
