import Stagnation.Grow.Reset

/-! A wave may be restarted in sheet coordinates with longitudinal
frequency K exp(-t). The even and odd halves commute with dilation. -/
open Tearing Set Filter Topology MeasureTheory
open Stagnation.Comoving Stagnation.Wave
noncomputable section
namespace Stagnation.Grow
variable {P S K t : ℝ}

theorem K_add (K t s : ℝ) : Wave.K K (t+s) = Wave.K (Wave.K K t) s := by
  rw [Wave.K,Wave.K,Wave.K,neg_add,Real.exp_add,mul_assoc]

theorem sheet_initial (S K : ℝ) : κ S K 0 = All.sheet S K := by
  simp [κ,Wave.K,All.sheet,δ,div_eq_mul_inv,mul_comm]
theorem sheet_at (S K t : ℝ) : κ S K t = All.sheet S K * Real.exp (-t) := by
  rw [κ,Wave.K,← mul_assoc,← sheet_initial]; simp [κ,Wave.K]
theorem κ_add (S K t s : ℝ) : κ S K (t+s) = κ S (Wave.K K t) s := by
  rw [κ,K_add,κ]
theorem r_clock (ht : 0 ≤ t) : r (clock t) = Real.exp (-t) := by rw [r,time_clock ht]

theorem translate {y : ℝ → ℂ} {s : ℝ} {a : ℂ}
    (ht : 0 ≤ t) (h : HasDerivWithinAt y a (Ici 0) (t+s)) :
    HasDerivWithinAt (fun x => y (t+x)) a (Ici 0) s := by
  have d : HasDerivWithinAt (fun y => t+y) 1 (Ici 0) s :=
    ((hasDerivAt_id' s).const_add t).hasDerivWithinAt
  have f : MapsTo (fun y => t+y) (Ici 0) (Ici 0) :=
    fun _ h => mem_Ici.mpr (add_nonneg ht (mem_Ici.mp h))
  simpa only [one_smul,Function.comp_def] using h.scomp s d f

theorem initial_of_mem {S K : ℝ} {W : State}
    (a : W.fst ∈ solK (κ S K 0)) (b : W.snd ∈ solK (κ S K 0)) :
    ∃ w : Initial S K, W = embed w := by
  refine ⟨WithLp.toLp 2 (⟨W.fst,a⟩,⟨W.snd,b⟩),?_⟩
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ CField CField).injective
  exact Prod.ext rfl rfl

theorem a_add (S K t s : ℝ) (W : State) :
    Wave.a S K (t+s) W = Wave.a S (Wave.K K t) s W := by
  funext x; rw [Wave.a,Wave.a,κ_add]
theorem g_add (S K t s : ℝ) (W : State) :
    Wave.g S K (t+s) W = Wave.g S (Wave.K K t) s W := by
  funext x; rw [Wave.g,Wave.g,κ_add]

set_option maxHeartbeats 600000 in
theorem shift_solves {v : Initial S K} {U : ℝ → State} (h : Wave.Solves P S K v U)
    (ht : 0 ≤ t) :
    ∃ w : Initial S (Wave.K K t), Wave.Solves P S (Wave.K K t) w (fun s => U (t+s)) := by
  have eq : κ S (Wave.K K t) 0 = κ S K t := by rw [← κ_add,add_zero]
  have m := h.2.2 t ht
  obtain ⟨w,i⟩ := initial_of_mem (W := U t) (S := S) (K := Wave.K K t)
    (by rw [eq]; exact m.1) (by rw [eq]; exact m.2.1)
  have f : MapsTo (fun y => t+y) (Ici 0) (Ici 0) :=
    fun _ h => mem_Ici.mpr (add_nonneg ht (mem_Ici.mp h))
  have c := h.2.1.comp (show ContinuousOn (fun s => t+s) (Ici 0) by fun_prop) f
  refine ⟨w,by simpa only [add_zero] using i,c,fun s hs => ?_⟩
  have a := h.2.2 _ (add_nonneg ht hs)
  rw [κ_add] at a
  refine ⟨a.1,a.2.1,fun φ c b => ?_⟩
  have j := (h.2.2 _ (add_nonneg ht hs)).2.2 φ c b
  have p := translate ht j.1
  have q := translate ht j.2
  simp only [a_add,g_add,κ_add,K_add] at p q
  exact ⟨p,q⟩

theorem field_unique {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (e : b = c)
    {u v : H1R × H1R} (h : fields hb u = fields hc v) : u = v := by
  subst c
  apply (potentialPair hb).injective
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).injective
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg WithLp.fst h
  exact congrArg WithLp.snd h

theorem back_stretch (ht : 0 ≤ t) (u : H1R) :
    H1R.RP (stretchL (Real.exp_pos t) u) = All.back (clock t) (H1R.RP u) ∧
    H1R.RM (stretchL (Real.exp_pos t) u) = All.back (clock t) (H1R.RM u) := by
  let f := H1R.toL u
  let g := Wave.D (Real.exp_pos t) f
  have h : (r (clock t))⁻¹ = Real.exp t := by rw [r_clock ht,Real.exp_neg,inv_inv]
  have p := Real.exp_pos t
  have a : (g : ℝ → ℂ) =ᵐ[μp] fun x => f (Real.exp t*x) :=
    ae_mono Measure.restrict_le_self (Wave.D_ae p f)
  constructor
  · apply H1.toL2_injective
    rw [All.back_val,h,H1R.toL2_RP,H1R.toL2_RP]
    apply Lp.ext
    change (resP g : ℝ → ℂ) =ᵐ[μp] rescale (Real.exp t) (resP f)
    filter_upwards [resP_ae g,a,rescale_ae p (resP f),
      Measure.QuasiMeasurePreserving.ae (dilation_null p) (resP_ae f)] with x b c d e
    rw [b,c,d,e]
  apply H1.toL2_injective
  rw [All.back_val,h,H1R.toL2_RM,H1R.toL2_RM]
  apply Lp.ext
  change (resM g : ℝ → ℂ) =ᵐ[μp] rescale (Real.exp t) (resM f)
  have e := Measure.QuasiMeasurePreserving.ae
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving (Wave.D_ae p f)
  have z : ∀ᵐ x ∂μp, g (-x) = f (Real.exp t*(-x)) := ae_mono Measure.restrict_le_self e
  filter_upwards [resM_ae g,z,rescale_ae p (resM f),
    Measure.QuasiMeasurePreserving.ae (dilation_null p) (resM_ae f)] with x b c d e
  rw [b,c,d,e,mul_neg]

theorem back_halves (ht : 0 ≤ t) (u : H1R) :
    (ev (stretchL (Real.exp_pos t) u) : H1) = All.back (clock t) (ev u) ∧
    (od (stretchL (Real.exp_pos t) u) : H1) = All.back (clock t) (od u) := by
  let v := stretchL (Real.exp_pos t) u
  obtain ⟨a,b⟩ := back_stretch ht u
  have left (u : H1R) : (ev u : H1) + od u = H1R.RP u := halves_left u
  have right (u : H1R) : (ev u : H1) - od u = H1R.RM u := halves_right u
  have h (x : ℝ) (hx : 0 < x) :
      H1.f (ev v) x = H1.f (All.back (clock t) (ev u)) x ∧
      H1.f (od v) x = H1.f (All.back (clock t) (od u)) x := by
    let y := x/r (clock t)
    have p : 0 ≤ y := (div_pos hx (r_pos _)).le
    have f (w : H1) : H1.f (All.back (clock t) w) x = H1.f w y := by
      simpa only [y,mul_div_cancel₀ _ (r_pos _).ne'] using All.back_f (clock t) w p
    have i := congrArg (fun w => H1.f w x) ((left v).trans a)
    have j := congrArg (fun w => H1.f w x) ((right v).trans b)
    simp only [H1.f_add,H1.f_sub,f] at i j ⊢
    rw [← left,H1.f_add] at i
    rw [← right,H1.f_sub] at j
    constructor
    · linear_combination i/2 + j/2
    linear_combination i/2 - j/2
  exact ⟨H1.eq_of_f fun x hx => (h x hx).1,H1.eq_of_f fun x hx => (h x hx).2⟩

theorem read_reset (hs : 0 < S) (hk : 0 < K) (ht : 0 ≤ t) {b : ℝ} (hb : 0 < b)
    (e : b = κ S K t) {u : H1R × H1R} {z : Blocks}
    (a : fields hb u = reconstruct hs hk t z) :
    vec (firstBlock u) = reset (clock t) (vec z.1) := by
  let v := blockPair.symm z
  let w := stretchL (Real.exp_pos t)
  have q : u = (w v.1,w v.2) := field_unique hb (κ_pos hs hk t) e a
  have f : z.1 = firstBlock v := (congrArg Prod.fst (blockPair.apply_symm_apply z)).symm
  rw [q,f]
  exact HH.ext' (back_halves ht v.1).1 (back_halves ht v.2).2

def Track (P S K : ℝ) (x : ℝ → HH) : Prop :=
  ∀ t ≥ 0, ∃ y : ℝ → Block, Continuous y ∧
    Differential Wave.Even H10 P S (Wave.K K t) (block (x t)) y ∧
    ∀ u ≥ 0, x (t+u) = reset (clock u) (vec (y (clock u)))

theorem track_solves (hs : 0 < S) (hk : 0 < K)
    {v : Initial S K} {U : ℝ → State} (h : Wave.Solves P S K v U) :
    Track P S K (fun t => vec (firstBlock (liftPair hs hk h t))) := by
  intro t ht
  obtain ⟨w,g⟩ := shift_solves h ht
  have kp : 0 < Wave.K K t := mul_pos hk (Real.exp_pos (-t))
  obtain ⟨y,a,-,e⟩ := block_of_solves hs kp g
  have i : (potentialPair (κ_pos hs kp 0)).symm w = liftPair hs hk h t := by
    apply field_unique (κ_pos hs kp 0) (κ_pos hs hk t) (by rw [← κ_add,add_zero])
    rw [liftPair_eq hs hk h _ ht]
    change asFields _ (potentialPair _ ((potentialPair _).symm w)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change embed w = U t
    simpa only [add_zero] using g.1.symm
  obtain ⟨z,c,d,f⟩ := All.extend_solution a
  have r : (toBlocks (κ_pos hs kp 0) w).1 = firstBlock (liftPair hs hk h t) := by
    rw [← i]; rfl
  rw [r] at d
  refine ⟨z,c,d,fun u hu => ?_⟩
  rw [f _ (clock_nonneg hu)]
  exact read_reset hs kp hu (κ_pos hs hk _) (κ_add _ _ _ _)
    ((liftPair_eq hs hk h _ (add_nonneg ht hu)).trans (e u hu))

end Stagnation.Grow
