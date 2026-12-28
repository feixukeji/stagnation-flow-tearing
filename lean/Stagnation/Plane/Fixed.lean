import Stagnation.Plane.Symbols

/-! Fixed transverse vector tests. For momentum the test is divergence
free at the differentiation time; the correction accounts for κ̇. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Wave
noncomputable section
namespace Stagnation.Cartesian
variable {φ ψ : ℝ → ℂ} {P S k t : ℝ} {U : ℝ → State}

theorem vanishing_factor {f v : ℝ → ℂ} {a : ℂ} (hf : HasDerivAt f a t)
    (hz : f t = 0) (hv : ContinuousWithinAt v (Ici 0) t) :
    HasDerivWithinAt (fun s => f s*v s) (a*v t) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have i := (hf.tendsto_slope.mono_left (nhdsWithin_mono t
    (show Ici 0 \ {t} ⊆ {t}ᶜ from fun _ h => h.2))).mul (hv.tendsto.mono_left
      (nhdsWithin_mono _ diff_subset))
  refine i.congr fun s => ?_
  simp only [slope_def_module,hz,sub_zero,zero_mul,Complex.real_smul,mul_assoc]

theorem kappa_der (S k t : ℝ) : HasDerivAt (fun s => (κ S k s:ℂ)) (-(κ S k t:ℂ)) t :=
  ((((hasDerivAt_id' t).fun_neg.exp.const_mul k).const_mul (δ S)).ofReal_comp).congr_deriv
    (by unfold κ K; push_cast; ring)

theorem mode_ds (hs : 0 < S) : 0 < δ S := inv_pos.mpr (Real.sqrt_pos.mpr hs)

namespace Mode
variable (h : Mode P S k U)
include h

theorem fixed_b (ht : 0 ≤ t) (p : Good φ) (q : Good ψ) :
    HasDerivWithinAt (fun s => dot (U s).snd φ ψ)
      (dot (U t).snd (flowTest (κ S k t) (-1) 1 φ) (flowTest (κ S k t) 1 1 ψ) +
       dot (U t).fst (bxTest (δ S) (K k t) (-1) φ ψ) (byTest (K k t) ψ)) (Ici 0) t := by
  let b := κ S k t
  let m := fun s => (κ S k s:ℂ)
  let l := fun s => Complex.I*(m s - m t)
  let y := fun s => a S k s (U s)
  have d : HasDerivAt l (-Complex.I*b) t :=
    (((kappa_der S k t).sub_const (m t)).const_mul Complex.I).congr_deriv (by unfold b; ring)
  have v := vanishing_factor d (by simp [l]) ((h.scalar_cont p).1 _ ht)
  have e : ∀ s ≥ 0, dot (U s).snd φ ψ =
      test (y s) (bt b φ ψ) + l s*test (y s) φ := by
    intro s hs
    rw [h.magnetic hs p q]
    have i := linear_test (F := bt (κ S k s) φ ψ) (h.mem hs).1 (good_bt p q b) p 1
      (l s) (by intro x; unfold l m b bt; ring)
    rw [one_mul] at i
    exact i
  obtain ⟨_,hv⟩ := h.sol
  have j := good_bt p q b
  have w := ((hv.2.2 t ht).2.2 _ j.1 j.2).1
  refine ((w.fun_add v).congr_of_eventuallyEq
    (by filter_upwards [self_mem_nhdsWithin] with s hs using e s hs) (e _ ht)).congr_deriv ?_
  rw [h.magnetic ht (good_flow p _ _ _) (good_flow q _ _ _),
    h.velocity ht (good_bx p q _ _ _) (good_by q _)]
  have z : Good (transport (bt b φ ψ) - L b (bt b φ ψ)) :=
    ⟨j.adv.1.sub (j.lap b).1,j.adv.2.sub (j.lap b).2⟩
  rw [linear_test (F := bt (κ S k t) _ _) (h.mem ht).1 z p 1 (-Complex.I*b)
    (fun x => (induction_flow p q b x).trans (by rw [one_mul])),
    scalar_test (φ := mulF (bt b φ ψ)) (F := vt (κ S k t) _ _) (K k t:ℂ)
      (induction_cross q (mode_ds h.hs) _)]
  unfold b; ring

theorem fixed_v (ht : 0 ≤ t) (p : Good φ) (q : Good ψ) (a : Diverges (κ S k t) φ ψ) :
    HasDerivWithinAt (fun s => dot (U s).fst φ ψ)
      (dot (U t).fst (flowTest (κ S k t) 1 P φ) (flowTest (κ S k t) (-1) P ψ) +
       dot (U t).snd (bxTest (δ S) (K k t) 1 φ ψ) (byTest (K k t) ψ)) (Ici 0) t := by
  let b := κ S k t
  let m := fun s => (κ S k s:ℂ)
  let l := fun s => m t*m s - (m s)^2
  let y := fun s => g S k s (U s)
  have d : HasDerivAt l ((b:ℂ)^2) t :=
    (((kappa_der S k t).const_mul (m t)).fun_sub ((kappa_der S k t).pow 2)).congr_deriv
      (by unfold b m; ring)
  have v := vanishing_factor d (by unfold l; ring) ((h.scalar_cont p).2 _ ht)
  have e : ∀ s ≥ 0, (b:ℂ)*dot (U s).fst φ ψ =
      test (y s) (L (κ S k s) φ) + l s*test (y s) φ := by
    intro s hs
    rw [h.velocity hs p q,← scalar_test (F := fun x => (b:ℂ)*vt (κ S k s) φ ψ x)
      (b:ℂ) (fun _ => rfl)]
    have i := linear_test (F := fun x => (b:ℂ)*vt (κ S k s) φ ψ x)
      (h.mem hs).2 (p.lap _) p 1 (l s)
      (fun x => (a.pair q (κ S k s) x).trans (by rw [one_mul]))
    rw [one_mul] at i
    exact i
  obtain ⟨_,hv⟩ := h.sol
  have w := ((hv.2.2 t ht).2.2 φ p.1 p.2).2
  have r := (w.fun_add v).congr_of_eventuallyEq (f₁ := fun s => (b:ℂ)*dot (U s).fst φ ψ)
    (by filter_upwards [self_mem_nhdsWithin] with s hs using e s hs) (e _ ht)
  have bp : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (κ_pos h.hs h.hk t).ne'
  refine ((r.const_mul (b:ℂ)⁻¹).congr_of_eventuallyEq
    (by filter_upwards with s; simp [bp]) (by simp [bp])).congr_deriv ?_
  rw [h.velocity ht (good_flow p _ _ _) (good_flow q _ _ _),
    h.magnetic ht (good_bx p q _ _ _) (good_by q _)]
  apply mul_left_cancel₀ bp
  rw [mul_inv_cancel_left₀ bp,mul_add (b:ℂ)]
  let F := fun x => L b (transport φ) x - P*L b (L b φ) x
  have i : Good F := by
    unfold F
    simpa only [one_mul,sub_eq_add_neg,neg_mul] using
      good_lin (p.adv.lap b) ((p.lap b).lap b) 1 (-P)
  have ef : test (y t) F = test (y t) (L b (transport φ)) - P*test (y t) (L b (L b φ)) := by
    rw [linear_test (F := F) (h.mem ht).2 (p.adv.lap b) ((p.lap b).lap b) 1 (-(P:ℂ))
      (fun x => by unfold F; ring)]
    ring
  have u : (b:ℂ)*test (y t) (vt b (flowTest b 1 P φ) (flowTest b (-1) P ψ)) =
      test (y t) F + (b:ℂ)^2*test (y t) φ := by
    rw [← scalar_test (F := fun x => (b:ℂ)*vt b (flowTest b 1 P φ) (flowTest b (-1) P ψ) x)
      (b:ℂ) (fun _ => rfl),linear_test (h.mem ht).2 i p 1 ((b:ℂ)^2)
        (fun x => (a.flow p q P x).trans (by rw [one_mul])),one_mul]
  have j : (b:ℂ)*test (Wave.a S k t (U t)) (bt b (bxTest (δ S) (K k t) 1 φ ψ)
      (byTest (K k t) ψ)) = -(K k t:ℂ)*test (Wave.a S k t (U t)) (force b φ) := by
    rw [← scalar_test (F := fun x => (b:ℂ)*bt b (bxTest (δ S) (K k t) 1 φ ψ)
      (byTest (K k t) ψ) x) (b:ℂ) (fun _ => rfl)]
    exact scalar_test _ (Diverges.cross a p q (mode_ds h.hs))
  unfold b y at *
  rw [u,j,ef]; ring

end Mode
end Stagnation.Cartesian
