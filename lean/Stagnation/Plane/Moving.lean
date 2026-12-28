import Stagnation.Plane.Fixed

/-! Product rule in the moving Fourier test. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Wave
noncomputable section
namespace Stagnation.Cartesian
variable {S P k t : ℝ} {Φ : Plane → Vec} {f g : Plane → ℝ}
  {φ ψ : ℝ → ℂ} {U : ℝ → State}

theorem dot_add (p : Good φ) (q : Good ψ) {v w : ℝ → ℂ} (a : Good v) (b : Good w) (u : CField) :
    dot u (φ+v) (ψ+w) = dot u φ ψ + dot u v w := by
  unfold dot
  rw [linear_test (F := φ+v) (LLn.memLp _) p a 1 1 (by intro x; simp),
    linear_test (F := ψ+w) (LLn.memLp _) q b 1 1 (by intro x; simp)]
  ring

theorem change_good (hs : 0 < S) (h : Slices.Smooth f) (k t : ℝ) :
    Good (changeTest S k t f) := by
  have p := proj_good hs (sy h) k t
  exact ⟨contDiff_const.mul p.1,p.2.mul_left⟩

theorem kernel_ip {a : LLn} (e : ∀ᵐ x ∂(volume : Measure ℝ), a x = conj (φ x)) (v : LLn) :
    ⟪a,v⟫_ℂ = test v φ := by
  rw [MeasureTheory.L2.inner_def,test]
  apply integral_congr_ae
  filter_upwards [e] with x i
  rw [RCLike.inner_apply,i,starRingEnd_self_apply]

theorem kernel_motion {a : ℝ → LLn} (c : ContinuousOn a (Ici 0)) (ht : 0 ≤ t)
    (hs : 0 < S) (h : Slices.Smooth f) (k : ℝ) :
    Tendsto (fun s => slope (fun u => test (a s) (proj S k u f)) t s)
      (oneSide t) (𝓝 (test (a t) (changeTest S k t f))) := by
  let d := conj (-Complex.I*Wave.K k t) • packet hs (sy h) k t
  have e : ∀ᵐ x ∂(volume : Measure ℝ), d x = conj (changeTest S k t f x) := by
    filter_upwards [packet_ae hs (sy h) k t,
      Lp.coeFn_smul (conj (-Complex.I*Wave.K k t)) (packet hs (sy h) k t)] with x u v
    rw [show d x = _ from v,Pi.smul_apply,smul_eq_mul,u,changeTest,← map_mul]
  rw [← kernel_ip e]
  have v : Tendsto (slope (packet hs h k) t) (oneSide t) (𝓝 d) :=
    (packet_deriv hs h k t).tendsto_slope.mono_left (nhdsWithin_mono _ fun _ p => p.2)
  refine (v.inner (𝕜 := ℂ) (one_cont c ht)).congr fun s => ?_
  rw [slope_def_module,slope_def_module]
  have m (x : LLn) (r : ℝ) : r • x = (r:ℂ) • x := (Complex.coe_smul _ _).symm
  rw [m,inner_smul_left,Complex.conj_ofReal,inner_sub_left,Complex.real_smul,
    kernel_ip (packet_ae hs h k s),kernel_ip (packet_ae hs h k t)]

theorem dot_motion {a : ℝ → CField} (c : ContinuousOn a (Ici 0)) (ht : 0 ≤ t)
    (hs : 0 < S) (h : Slices.Smooth f) (j : Slices.Smooth g) {z : ℂ}
    (d : HasDerivWithinAt (fun s => dot (a s) (proj S k t f) (proj S k t g)) z (Ici 0) t) :
    HasDerivWithinAt (fun s => dot (a s) (proj S k s f) (proj S k s g))
      (z+dot (a t) (changeTest S k t f) (changeTest S k t g)) (Ici 0) t := by
  have p := kernel_motion ((coord_continuous 0).comp_continuousOn c) ht hs h k
  have q := kernel_motion ((coord_continuous 1).comp_continuousOn c) ht hs j k
  rw [hasDerivWithinAt_iff_tendsto_slope] at d ⊢
  refine (d.add (p.add q)).congr fun s => ?_
  simp only [slope_def_module,dot,Function.comp_apply,← smul_add]
  congr 1; abel

def modePair (S k t : ℝ) (u : CField) (Φ : Plane → Vec) :=
  dot u (proj S k t (part Φ 0)) (proj S k t (part Φ 1))

theorem mode_st (hs : 0 < S) (h : Nice Φ) (k t σ ν : ℝ) (u : CField) :
    modePair S k t u (stretch σ (ν/S) Φ) =
      dot u (flowTest (κ S k t) (-σ) ν (proj S k t (part Φ 0)))
        (flowTest (κ S k t) σ ν (proj S k t (part Φ 1))) +
      dot u (changeTest S k t (part Φ 0)) (changeTest S k t (part Φ 1)) := by
  rw [modePair,(h.stretch_parts _ _).1,(h.stretch_parts _ _).2,
    ← dot_add (good_flow (proj_good hs (h.comp 0) k t) _ _ _)
      (good_flow (proj_good hs (h.comp 1) k t) _ _ _)
      (change_good hs (h.comp 0) k t) (change_good hs (h.comp 1) k t)]
  exact congrArg₂ (dot u) (funext (proj_adv hs (h.comp 0) _ _ _ _))
    (funext (proj_adv hs (h.comp 1) _ _ _ _))

theorem mode_te (hs : 0 < S) (h : Nice Φ) (k t σ : ℝ) (u : CField) :
    modePair S k t u (tension S σ Φ) =
      dot u (bxTest (δ S) (K k t) σ (proj S k t (part Φ 0)) (proj S k t (part Φ 1)))
        (byTest (K k t) (proj S k t (part Φ 1))) := by
  rw [modePair,(h.tension_parts _ _).1,(h.tension_parts _ _).2]
  exact congrArg₂ (dot u) (funext (proj_crossX hs (h.comp 0) (h.comp 1) _ _ _))
    (funext (proj_crossY hs (h.comp 1) _ _))

theorem Mode.induction (h : Mode P S k U) (p : Nice Φ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => modePair S k s (U s).snd Φ)
      (modePair S k t (U t).snd (stretch 1 (1/S) Φ) +
        modePair S k t (U t).fst (tension S (-1) Φ)) (Ici 0) t := by
  obtain ⟨_,e⟩ := h.sol
  have c : ContinuousOn (fun s => (U s).snd) (Ici 0) :=
    (WithLp.sndL 2 ℂ CField CField).continuous.comp_continuousOn e.2.1
  rw [mode_st h.hs p,mode_te h.hs p,add_right_comm]
  exact dot_motion c ht h.hs (p.comp 0) (p.comp 1)
    (h.fixed_b ht (proj_good h.hs (p.comp 0) k t) (proj_good h.hs (p.comp 1) k t))

theorem Mode.momentum (h : Mode P S k U) (p : Nice Φ) (a : divTest Φ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => modePair S k s (U s).fst Φ)
      (modePair S k t (U t).fst (stretch (-1) (P/S) Φ) +
        modePair S k t (U t).snd (tension S 1 Φ)) (Ici 0) t := by
  obtain ⟨_,e⟩ := h.sol
  have c : ContinuousOn (fun s => (U s).fst) (Ici 0) :=
    (WithLp.fstL 2 ℂ CField CField).continuous.comp_continuousOn e.2.1
  rw [mode_st h.hs p,mode_te h.hs p,neg_neg,add_right_comm]
  exact dot_motion c ht h.hs (p.comp 0) (p.comp 1)
    (h.fixed_v ht (proj_good h.hs (p.comp 0) k t) (proj_good h.hs (p.comp 1) k t)
      (proj_div p.1 p.2 a S k t))

end Stagnation.Cartesian
