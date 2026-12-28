import Stagnation.Pullback

/-! A moving spatial test in an energy-class trajectory. The product rule
uses strong continuity of the trajectory and the derivative for fixed tests. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

variable {t S k P : ℝ} {u : ℝ → H1R}

def oneSide (t : ℝ) := 𝓝[Ici 0 \ {t}] t

theorem moving_pair {b : ℝ → H1R → ℂ} {v : ℝ → H1R} {d : H1R} {a : ℂ}
    (lin : ∀ (s : ℝ) (p q : H1R) (r : ℝ), b s (r • (p-q)) = r • (b s p - b s q))
    (c : ∀ w : ℝ → H1R, Tendsto w (oneSide t) (𝓝 d) →
      Tendsto (fun s => b s (w s)) (oneSide t) (𝓝 (b t d)))
    (dv : HasDerivAt v d t)
    (e : HasDerivWithinAt (fun s => b s (v t)) a (Ici 0) t) :
    HasDerivWithinAt (fun s => b s (v s)) (a + b t d) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at e ⊢
  have g : Tendsto (slope v t) (oneSide t) (𝓝 d) :=
    dv.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ h => h.2)
  refine (e.add (c _ g)).congr fun s => ?_
  simp only [slope_def_module,lin,← smul_add]
  congr 1; abel

theorem ip0_lin (s : ℝ) (p q v : H1R) :
    ip0 (s • (p-q)) v = s • (ip0 p v - ip0 q v) := by
  rw [show s • (p-q) = (s:ℂ) • (p-q) from rfl,ip0,map_smul,map_sub,inner_smul_left,
    inner_sub_left,Complex.conj_ofReal,Complex.real_smul]; rfl

theorem lap_lin (S k t s : ℝ) (p q v : H1R) :
    physicalLap S k t (s • (p-q)) v =
      s • (physicalLap S k t p v - physicalLap S k t q v) := by
  unfold physicalLap scaledIP
  rw [ip0_lin,show s • (p-q) = (s:ℂ) • (p-q) from rfl]
  unfold ip1
  rw [map_smul,map_sub,inner_smul_left,inner_sub_left,Complex.conj_ofReal,Complex.real_smul,
    Complex.real_smul]; ring

theorem one_cont {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (c : ContinuousOn f (Ici 0)) (ht : 0 ≤ t) : Tendsto f (oneSide t) (𝓝 (f t)) :=
  (c t ht).tendsto.mono_left (nhdsWithin_mono _ diff_subset)

theorem ip0_cont (hu : ContinuousOn u (Ici 0)) (ht : 0 ≤ t)
    {w : ℝ → H1R} {v : H1R} (hw : Tendsto w (oneSide t) (𝓝 v)) :
    Tendsto (fun s => ip0 (w s) (u s)) (oneSide t) (𝓝 (ip0 v (u t))) :=
  ((H1R.toL.continuous.tendsto _).comp hw).inner
    ((H1R.toL.continuous.tendsto _).comp (one_cont hu ht))

theorem lap_cont (S k : ℝ) (hu : ContinuousOn u (Ici 0)) (ht : 0 ≤ t)
    {w : ℝ → H1R} {v : H1R} (hw : Tendsto w (oneSide t) (𝓝 v)) :
    Tendsto (fun s => physicalLap S k s (w s) (u s)) (oneSide t)
      (𝓝 (physicalLap S k t v (u t))) := by
  have a := one_cont (f := fun s => (Real.exp (2*s):ℂ)) (by fun_prop) ht
  have b := one_cont (f := fun s => (c S k (clock s):ℂ))
    (Complex.continuous_ofReal.comp ((c_cont S k).comp clock_cont)).continuousOn ht
  have e : Tendsto (fun s => ip1 (w s) (u s)) (oneSide t) (𝓝 (ip1 v (u t))) :=
    ((H1R.d.continuous.tendsto _).comp hw).inner
      ((H1R.d.continuous.tendsto _).comp (one_cont hu ht))
  exact a.mul (e.add (b.mul (ip0_cont hu ht hw)))

variable {φ : ℝ → ℂ} {z : Blocks} {y : ℝ → H1R × H1R}

theorem Material.moving_flux (h : Material P S k z y) (hs : 0 < S) (hk : 0 < k)
    (p : Good φ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ip0 (probe p s) (moving y s).1)
      (-physicalLap S k t (probe p t) (moving y t).1 +
       K k t * mag (clock t) (probe p t) (moving y t).2 +
       ip0 (probe p.adv t) (moving y t).1) (Ici 0) t :=
  moving_pair (b := fun s v => ip0 v (moving y s).1)
    (fun _ p q r => ip0_lin r p q _) (fun _ => ip0_cont h.cont.fst ht)
    (probe_deriv p t) (h.flux hs hk _ ht)

theorem Material.moving_momentum (h : Material P S k z y) (hs : 0 < S) (hk : 0 < k)
    (p : Good φ) {ψ : ℝ → H1R} (cψ : Continuous ψ)
    (eq : ∀ s ≥ 0, ∀ u, ip0 u (ψ s) = scaledIP (c S k (clock s)) u (probe p t))
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => physicalLap S k s (probe p s) (moving y s).2)
      (-(P:ℂ)*Real.exp (2*t)*physicalLap S k t (ψ t) (moving y t).2 -
        (K k t:ℂ)*Real.exp (2*t)*stress (c S k (clock t)) (clock t) (probe p t) (moving y t).1 +
        physicalLap S k t (probe p.adv t) (moving y t).2) (Ici 0) t :=
  moving_pair (b := fun s v => physicalLap S k s v (moving y s).2)
    (fun s p q r => lap_lin S k s r p q _) (fun _ => lap_cont S k h.cont.snd ht)
    (probe_deriv p t) (h.momentum hs hk _ cψ eq ht)

end Stagnation.Wave
