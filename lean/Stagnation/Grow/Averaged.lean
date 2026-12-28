import Stagnation.Grow.Rates
import Stagnation.All.Integral

/-! Integrated frozen comparison, valid for energy data. The initial
interval is allowed to include τ = 0. -/
open Tearing Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Grow
variable {P k d s H r T : ℝ} {R : HH} {y f : ℝ → HH}

structure Forced (P k d : ℝ) (y f : ℝ → HH) : Prop where
  continuous : Continuous y
  source : Continuous f
  graph : ∀ h > 0, ∀ t ≥ 0, Graph P k d (Comoving.avg y h t)
    (Comoving.diff y h t - Comoving.avg f h t)

theorem E_cont {X : Type*} [TopologicalSpace X] {u : X → HH} (k : ℝ) (c : Continuous u) :
    Continuous fun x => E k (u x) := by
  have t := Complex.continuous_re.comp (c.inner (𝕜 := ℂ) ((enOp k).continuous.comp c))
  change Continuous (fun x => (pair k (u x) (u x)).re) at t
  simpa only [pair_self,Complex.ofReal_re] using t

theorem N_cont {X : Type*} [TopologicalSpace X] {u : X → HH} (k d : ℝ) (c : Continuous u) :
    Continuous fun x => N k d (u x) :=
  (E_cont k c).add ((((coord d).continuous.comp c).norm.pow 2).div_const _)

theorem amp_cont {X : Type*} [TopologicalSpace X] {u : X → HH} (k d : ℝ) (R : HH)
    (c : Continuous u) : Continuous fun x => amp k d R (u x) := by
  simp only [amp,← coeff_apply]
  exact continuous_const.mul (((coeff k R).continuous.comp c).norm.pow 2)

theorem comp_cont {X : Type*} [TopologicalSpace X] {u : X → HH} (k : ℝ) (R : HH)
    (c : Continuous u) : Continuous fun x => complement k R (u x) := by
  simp only [← proj_apply]; exact (proj k R).continuous.comp c

theorem sum_cont {X : Type*} [TopologicalSpace X] {u : X → HH} (k d : ℝ) (R : HH)
    (c : Continuous u) : Continuous fun x => sum k d R (u x) :=
  (amp_cont k d R c).add (E_cont k (comp_cont k R c))

theorem loss_cont {X : Type*} [TopologicalSpace X] {u v : X → HH} (k d r : ℝ) (R : HH)
    (c : Continuous u) (a : Continuous v) : Continuous fun x => loss k d r R (u x) (v x) :=
  ((continuous_const.mul (amp_cont k d R c)).add ((amp_cont k d R a).div_const _)).add
    ((continuous_const.mul (N_cont k d (comp_cont k R c))).add
      (continuous_const.mul (N_cont k d (comp_cont k R a))))

theorem forced_integral (b : Forced P k d y f) (ht : 0 ≤ T)
    {G : ℝ → HH → ℝ} {J : ℝ → HH → HH → ℝ}
    (cg : Continuous (Function.uncurry G))
    (cj : Continuous fun z : ℝ × HH × HH => J z.1 z.2.1 z.2.2)
    (h : ∀ (w : ℝ → HH) (v a : HH) (t : ℝ), 0 < t → HasDerivAt w v t →
      Graph P k d (w t) (v-a) → ∃ q ≤ J t (w t) a, HasDerivAt (fun u => G u (w u)) q t) :
    G T (y T) - G 0 (y 0) ≤ ∫ t in (0:ℝ)..T, J t (y t) (f t) := by
  let g := fun h t => G t (Comoving.avg y h t)
  let j := fun h t => J t (Comoving.avg y h t) (Comoving.avg f h t)
  have c : Continuous (Function.uncurry g) :=
    cg.comp (continuous_snd.prodMk (Comoving.avg_cont b.continuous))
  have u : Continuous (Function.uncurry j) :=
    cj.comp (continuous_snd.prodMk ((Comoving.avg_cont b.continuous).prodMk
      (Comoving.avg_cont b.source)))
  have p (a : ℝ) (ha : 0 < a) : g a T - g a 0 ≤ ∫ t in (0:ℝ)..T, j a t :=
    Comoving.integrate_upper
      (c.comp ((continuous_const (y := a)).prodMk continuous_id))
      (u.comp ((continuous_const (y := a)).prodMk continuous_id))
      (fun t ht => h _ _ _ t ht (Comoving.avg_deriv b.continuous ha t) (b.graph a ha t ht.le)) ht
  simpa only [g,j,Comoving.avg_zero] using All.pass_average g j c u p

def atten (s t : ℝ) := Real.exp (-2*s*t)
theorem atten_pos (s t : ℝ) : 0 < atten s t := Real.exp_pos _
theorem atten_cont (s : ℝ) : Continuous (atten s) := by unfold atten; fun_prop
theorem atten_deriv (s t : ℝ) : HasDerivAt (atten s) (atten s t * (-2*s)) t :=
  ((hasDerivAt_id' t).const_mul (-2*s)).exp.congr_deriv (by rw [mul_one]; rfl)

namespace Forced
variable (b : Forced P k d y f) (hp : 0 ≤ P) (hk : 0 < k) (hn : Split k d H R)
  (g : Graph P k d R ((s:ℂ) • R)) (hr : 0 < r)
include b hp hk hn g hr

theorem total (hs : 0 ≤ s) (ht : 0 ≤ T) :
    atten s T*sum k d R (y T) - sum k d R (y 0) ≤
      ∫ t in (0:ℝ)..T, atten s t * loss k d r R (y t) (f t) := by
  have h := forced_integral b ht
    (G := fun t U => atten s t * sum k d R U)
    (J := fun t U f => atten s t * loss k d r R U f)
    (((atten_cont s).comp continuous_fst).mul (sum_cont k d R continuous_snd))
    (((atten_cont s).comp continuous_fst).mul
      (loss_cont k d r R (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
  rw [show atten s 0 = 1 by simp [atten],one_mul] at h
  apply h
  intro w v a t _ e z
  refine ⟨_,?_,(atten_deriv s t).fun_mul
    ((amp_hasDeriv e k d R).fun_add (perp_hasDeriv e k R))⟩
  have p := (abs_le.mp (amp_error hn.dp hk hr g z)).2
  have q := perp_error hp hn.dp hk hr g z
  have l := mul_nonneg hs (hn.perp_nn (w t))
  unfold loss sum
  linarith only [mul_le_mul_of_nonneg_left (add_le_add p q) (atten_pos s t).le,
    mul_nonneg (atten_pos s t).le l]

omit hp in
theorem growing (ht : 0 ≤ T) :
    amp k d R (y 0) - atten s T * amp k d R (y T) ≤
      ∫ t in (0:ℝ)..T, atten s t * loss k d r R (y t) (f t) := by
  have h := forced_integral b ht
    (G := fun t U => -(atten s t * amp k d R U))
    (J := fun t U f => atten s t * loss k d r R U f)
    ((((atten_cont s).comp continuous_fst).mul (amp_cont k d R continuous_snd)).neg)
    (((atten_cont s).comp continuous_fst).mul
      (loss_cont k d r R (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
  rw [show atten s 0 = 1 by simp [atten],one_mul,neg_sub_neg] at h
  apply h
  intro w v a t _ e z
  refine ⟨_,?_,((atten_deriv s t).fun_mul (amp_hasDeriv e k d R)).fun_neg⟩
  have p := (abs_le.mp (amp_error hn.dp hk hr g z)).1
  have u : 0 ≤ r*N k d (complement k R (w t)) + (4/r)*N k d (complement k R a) :=
    add_nonneg (mul_nonneg hr.le (N_nn _ hn.dp _))
      (mul_nonneg (by positivity) (N_nn _ hn.dp _))
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left p (atten_pos s t).le,mul_nonneg (atten_pos s t).le u]

theorem stable (ht : 0 ≤ T) :
    perp k R (y T) - perp k R (y 0) ≤ ∫ t in (0:ℝ)..T, loss k d r R (y t) (f t) := by
  apply forced_integral b ht (G := fun _ U => perp k R U) (J := fun _ U f => loss k d r R U f)
    (E_cont k (comp_cont k R continuous_snd))
    (loss_cont k d r R (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
  intro w v a t _ e z
  exact ⟨_,(perp_error hp hn.dp hk hr g z).trans (le_add_of_nonneg_left (add_nonneg
    (mul_nonneg hr.le (amp_nn hn.dp _ _ _)) (div_nonneg (amp_nn hn.dp _ _ _) hr.le))),
    perp_hasDeriv e k R⟩

end Forced
end Stagnation.Grow
