import Stagnation.Lift
import Stagnation.Totality
/-! Remove transport from the Eulerian weak equations of an arbitrary
solution. The material test is kept fixed by subtracting its velocity
in the product rule. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

variable {t S k P : ℝ} {v : Initial S k} {U : ℝ → State} {y : ℝ → H1R × H1R}
variable {φ : ℝ → ℂ}

theorem fixed_pair {b : ℝ → H1R → ℂ} {v : ℝ → H1R} {d : H1R} {a : ℂ}
    (lin : ∀ (s : ℝ) (p q : H1R) (r : ℝ), b s (r • (p-q)) = r • (b s p - b s q))
    (c : ∀ w : ℝ → H1R, Tendsto w (oneSide t) (𝓝 d) →
      Tendsto (fun s => b s (w s)) (oneSide t) (𝓝 (b t d)))
    (dv : HasDerivAt v d t)
    (e : HasDerivWithinAt (fun s => b s (v s)) (a + b t d) (Ici 0) t) :
    HasDerivWithinAt (fun s => b s (v t)) a (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at e ⊢
  have g : Tendsto (slope v t) (oneSide t) (𝓝 d) :=
    dv.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ h => h.2)
  have h := e.sub (c _ g)
  rw [add_sub_cancel_right] at h
  refine h.congr fun s => ?_
  simp only [slope_def_module,lin,← smul_sub]
  congr 1; abel

theorem freeze (p : Good φ) (t : ℝ) :
    ∃ ψ : ℝ → ℂ, ∃ q : Good ψ, probe q t = probe p 0 := by
  let ψ := fun x : ℝ => (Real.exp t:ℂ) * φ (Real.exp t*x)
  have q : Good ψ := by
    refine ⟨contDiff_const.mul (p.1.comp (contDiff_const.mul contDiff_id)),?_⟩
    obtain ⟨R,hR,e⟩ := Line.bounded_support p.2
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(R/Real.exp t)) (b := R/Real.exp t))
    intro x hx
    apply abs_le.mp
    by_contra! k
    have b : R ≤ |Real.exp t*x| := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
      exact ((div_lt_iff₀ (Real.exp_pos _)).mp k).le
    exact hx (by simp [ψ,e _ b])
  refine ⟨ψ,q,H1R.toL_injective ?_⟩
  apply Lp.ext
  filter_upwards [probe_val q t,probe_val p 0] with x a b
  rw [a,b,pull,pull]
  have m : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  simp only [ψ,← mul_assoc,m,map_mul,Complex.conj_ofReal,neg_zero,Real.exp_zero,one_mul,
    pow_one,Complex.ofReal_one]
  rw [← Complex.ofReal_mul,mul_comm (Real.exp (-t)), m]; simp

theorem spatial_potentials {hs : 0 < S} {hk : 0 < k} (h : Spatial S k U y hs hk)
    (ht : 0 ≤ t) :
    a S k t (U t) =ᵐ[volume] pulled t (y t).1 ∧
    g S k t (U t) =ᵐ[volume] pulled t (y t).2 := by
  rw [h.2 t ht]
  have a := a_recovered hs hk t (blockPair (y t))
  have b := g_recovered hs hk t (blockPair (y t))
  rw [ContinuousLinearEquiv.symm_apply_apply] at a b
  exact ⟨a,b⟩

def rhsA (S k t : ℝ) (y : H1R × H1R) (u : H1R) :=
  -physicalLap S k t u y.1 + K k t * mag (clock t) u y.2
def rhsG (P S k t : ℝ) (y : H1R × H1R) (u w : H1R) :=
  -(P:ℂ)*Real.exp (2*t)*physicalLap S k t w y.2 -
    (K k t:ℂ)*Real.exp (2*t)*stress (c S k (clock t)) (clock t) u y.1

variable {hs : 0 < S} {hk : 0 < k}

theorem fixed_flux (h : Solves P S k v U) (e : Spatial S k U y hs hk)
    (p : Good φ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ip0 (probe p 0) (y s).1)
      (rhsA S k t (y t) (probe p 0)) (Ici 0) t := by
  obtain ⟨ψ,q,z⟩ := freeze p t
  rw [← z]
  refine fixed_pair (b := fun s w => ip0 w (y s).1)
    (fun _ p q r => ip0_lin r p q _) (fun _ => ip0_cont e.1.fst ht) (probe_deriv q t) ?_
  have d := ((h.2.2 t ht).2.2 ψ q.1 q.2).1
  have a : ∀ s ≥ 0, ip0 (probe q s) (y s).1 = test (Wave.a S k s (U s)) ψ := fun s h =>
    ((test_congr (spatial_potentials e h).1 ψ).trans (test_ip s _ q)).symm
  refine (d.congr_of_eventuallyEq (by filter_upwards [self_mem_nhdsWithin] with s h using a s h)
    (a t ht)).congr_deriv ?_
  obtain ⟨f,g⟩ := spatial_potentials e ht
  rw [test_congr f,test_congr g,test_diff q.adv (q.lap _),test_ip _ _ q.adv,
    test_lap S k ht _ q,test_mag ht _ q,rhsA]
  ring

theorem fixed_vort (h : Solves P S k v U) (e : Spatial S k U y hs hk)
    (p : Good φ) (ht : 0 ≤ t) (w : H1R)
    (hw : ∀ u, ip0 u w = scaledIP (c S k (clock t)) u (probe p 0)) :
    HasDerivWithinAt (fun s => physicalLap S k s (probe p 0) (y s).2)
      (rhsG P S k t (y t) (probe p 0) w) (Ici 0) t := by
  obtain ⟨ψ,q,z⟩ := freeze p t
  have he : w = dual S k t q t := by
    apply H1R.toL_injective
    have f : ∀ u, ip0 u w = ip0 u (dual S k t q t) := fun u => by
      rw [dual_eq,z,hw]
    have b := f (w-dual S k t q t)
    unfold ip0 at b
    rw [map_sub] at b
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℂ),inner_sub_right,b,sub_self]
  rw [he,← z]
  refine fixed_pair (b := fun s w => physicalLap S k s w (y s).2)
    (fun s p q r => lap_lin S k s r p q _) (fun _ => lap_cont S k e.1.snd ht) (probe_deriv q t) ?_
  have d := ((h.2.2 t ht).2.2 ψ q.1 q.2).2
  have a : ∀ s ≥ 0, physicalLap S k s (probe q s) (y s).2 =
      test (g S k s (U s)) (L (κ S k s) ψ) := fun s h =>
    ((test_congr (spatial_potentials e h).2 _).trans (test_lap S k h _ q)).symm
  refine (d.congr_of_eventuallyEq (by filter_upwards [self_mem_nhdsWithin] with s h using a s h)
    (a t ht)).congr_deriv ?_
  obtain ⟨f,g⟩ := spatial_potentials e ht
  rw [test_congr f,test_congr g,test_congr g,test_lap S k ht _ q.adv,
    test_lap S k ht _ (q.lap _),← stress_value S k ht q,← physicalLap_dual S k q ht,rhsG]
  ring
end Stagnation.Wave
