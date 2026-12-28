import Stagnation.All.Cancellation

/-! Time averaging for an energy corrected by an arbitrary bounded symmetric
operator on the flux. The free test J specifies the point at which to
bound the concave quadratic in La by its tangent. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.All

abbrev Mult := L2 →L[ℂ] L2

structure Correction where
  op : ℝ → Mult
  dot : ℝ → Mult
  cont : Continuous op
  dcont : Continuous dot
  der : ∀ s > 0, HasDerivAt op (dot s) s
  sym : ∀ s u v, ⟪op s u,v⟫_ℂ = ⟪u,op s v⟫_ℂ

def potential : Correction := ⟨pot,potD,pot_cont,potD_cont,fun _ h => pot_deriv h,pot_sym⟩

variable {X : Submodule ℂ H1} [CompleteSpace X]

def quad (R : Correction) (s : ℝ) (x : X) :=
  (⟪val X x,R.op s (val X x)⟫_ℂ).re

def corrected (R : Correction) (c s : ℝ) (x : X) := en c x - quad R s x

def residual (b : ℝ) (x f : X) := f - (1-b) • x

def cost (R : Correction) (b s : ℝ) (x j : X) :=
  ‖R.op s (val X x) + val X j‖^2 / 4 - form b x j -
    (⟪val X x,R.dot s (val X x)⟫_ℂ).re / 2

def production (R : Correction) (b s : ℝ) (x f j : X) :=
  2*(form b x (residual b x f) -
    (⟪R.op s (val X x),val X (residual b x f)⟫_ℂ).re + cost R b s x j)

theorem re_swap (u v : L2) : (⟪u,v⟫_ℂ).re = (⟪v,u⟫_ℂ).re := by
  rw [← inner_conj_symm,Complex.conj_re]

theorem quad_deriv (R : Correction) {s : ℝ} {x : ℝ → X} {v : X}
    (hs : 0 < s) (d : HasDerivAt x v s) :
    HasDerivAt (fun u => quad R u (x u))
      (2*(⟪R.op s (val X (x s)),val X v⟫_ℂ).re +
        (⟪val X (x s),R.dot s (val X (x s))⟫_ℂ).re) s := by
  have h := hd_clm (hasDerivAt_const s (val X)) d
  simp only [zero_apply,zero_add] at h
  have a := h.inner ℂ (hd_clm (R.der s hs) h)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s a).congr_deriv ?_
  rw [Complex.reCLM_apply,inner_add_right,Complex.add_re,Complex.add_re,← R.sym,
    re_swap (val X v)]
  ring

theorem residual_form {x w : X} (e : mass X w = x) (b : ℝ) (j : X) :
    form b x j = (⟪val X j,val X (residual b x w)⟫_ℂ).re := by
  have l := mass_form j w
  rw [e,inner_decomp] at l
  rw [residual,map_sub,show (1-b) • x = ((1-b:ℝ):ℂ) • x from rfl,map_smul,inner_sub_right,inner_smul_right,
    ← l,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,form,re_swap (dx X x),
    re_swap (val X x)]
  ring

theorem tangent (a b c : L2) :
    -‖c‖^2 + (⟪a,c⟫_ℂ).re ≤ ‖a+b‖^2/4 - (⟪b,c⟫_ℂ).re := by
  have h := (Complex.re_le_norm (⟪a+b,c⟫_ℂ)).trans (norm_inner_le_norm _ _)
  rw [inner_add_left,Complex.add_re] at h
  linarith only [h,sq_nonneg (‖a+b‖-2*‖c‖)]

theorem corrected_rate (R : Correction) {x f v : X} {b s : ℝ}
    (e : mass X (f-v) = x) (j : X) :
    2*form b x v - (2*(⟪R.op s (val X x),val X v⟫_ℂ).re +
      (⟪val X x,R.dot s (val X x)⟫_ℂ).re) ≤ production R b s x f j := by
  let w := residual b x (f-v)
  have h : v = residual b x f - w := by unfold w residual; abel
  have g : form b x w = ‖val X w‖^2 := (residual_form e b w).trans (re_self _)
  have a := tangent (R.op s (val X x)) (val X j) (val X w)
  rw [h,form_sub,g,map_sub,inner_sub_right,Complex.sub_re,production,cost,residual_form e b j]
  unfold w at *
  linarith only [a]

section continuous
variable {Z : Type*} [TopologicalSpace Z] {b s : Z → ℝ} {x f j : Z → X}

theorem corrected_cont (R : Correction) (cb : Continuous b) (cs : Continuous s)
    (cx : Continuous x) : Continuous (fun u => corrected R (b u) (s u) (x u)) := by
  have a := (val X).continuous.comp cx
  exact (en_cont cb cx).sub (Complex.continuous_re.comp
    (a.inner (𝕜 := ℂ) ((R.cont.comp cs).clm_apply a)))

theorem production_cont (R : Correction) (cb : Continuous b) (cs : Continuous s)
    (cx : Continuous x) (cf : Continuous f) (cj : Continuous j) :
    Continuous (fun u => production R (b u) (s u) (x u) (f u) (j u)) := by
  have a := (val X).continuous.comp cx
  have m := (R.cont.comp cs).clm_apply a
  have n := (R.dcont.comp cs).clm_apply a
  have v : Continuous (fun u => residual (b u) (x u) (f u)) :=
    cf.sub ((continuous_const.sub cb).smul cx)
  have h := Complex.continuous_re.comp (m.inner (𝕜 := ℂ) ((val X).continuous.comp v))
  have k := Complex.continuous_re.comp (a.inner (𝕜 := ℂ) n)
  have l := (((m.add ((val X).continuous.comp cj)).norm.pow 2).div_const (4:ℝ)).sub
    (form_cont cb cx cj)
  exact continuous_const.mul (((form_cont cb cx v).sub h).add (l.sub (k.div_const 2)))

end continuous

theorem pass_average {T : ℝ} (g f : ℝ → ℝ → ℝ)
    (cg : Continuous (Function.uncurry g)) (cf : Continuous (Function.uncurry f))
    (e : ∀ h > 0, g h T - g h 0 ≤ ∫ t in (0:ℝ)..T, f h t) :
    g 0 T - g 0 0 ≤ ∫ t in (0:ℝ)..T, f 0 t := by
  have l : Continuous (fun h => g h T - g h 0) :=
    (cg.comp ((continuous_id (X := ℝ)).prodMk (continuous_const (y := T)))).sub
      (cg.comp ((continuous_id (X := ℝ)).prodMk (continuous_const (y := (0:ℝ)))))
  have a : Continuous (fun h => ∫ t in (0:ℝ)..T, f h t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) cf _ _
  exact le_of_tendsto_of_tendsto
    ((l.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    ((a.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with h hh using e h hh)

theorem average_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) {y f : ℝ → E} (cy : Continuous y) (cf : Continuous f)
    (d : ∀ s > 0, HasDerivAt (fun u => M (y u)) (M (f s) - y s) s)
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    M (Comoving.avg f h t - diff y h t) = Comoving.avg y h t := by
  simpa only [one_smul] using average_mass M (ν := 1) cy cf
    (fun s p => by rw [one_smul]; exact d s p) hh ht

set_option maxHeartbeats 600000 in
theorem corrected_integral (R : Correction) (S K : ℝ) {x f j : ℝ → X}
    (cx : Continuous x) (cf : Continuous f) (cj : Continuous j)
    (d : ∀ s > 0, HasDerivAt (fun u => mass X (x u)) (mass X (f s) - x s) s)
    {T : ℝ} (ht : 0 ≤ T) :
    corrected R (c S K T) T (x T) - corrected R (c S K 0) 0 (x 0) ≤
      ∫ s in (0:ℝ)..T, production R (c S K s) s (x s) (f s) (j s) := by
  let g := fun h s => corrected R (c S K s) s (Comoving.avg x h s)
  let u := fun h s => production R (c S K s) s (Comoving.avg x h s)
    (Comoving.avg f h s) (j s)
  have a := c_cont S K
  have a1 : Continuous (Function.uncurry g) :=
    corrected_cont R (a.comp continuous_snd) continuous_snd (avg_cont cx)
  have a2 : Continuous (Function.uncurry u) :=
    production_cont R (a.comp continuous_snd) continuous_snd (avg_cont cx)
      (avg_cont cf) (cj.comp continuous_snd)
  have e : ∀ h > 0, g h T - g h 0 ≤ ∫ s in (0:ℝ)..T, u h s := by
    intro h hh
    have i : Continuous (g h) := corrected_cont R a continuous_id (avg_slice cx h)
    have k : Continuous (u h) :=
      production_cont R a continuous_id (avg_slice cx h) (avg_slice cf h) cj
    refine integrate_upper i k (fun t hx => ?_) ht
    obtain ⟨_,b,hb,db⟩ := c_decreasing S K t hx
    have dy := avg_deriv cx hh t
    have m := average_one (mass X) cx cf d hh hx.le
    refine ⟨_,?_,(en_deriv dy db).fun_sub (quad_deriv R hx dy)⟩
    exact le_trans (sub_le_sub_right (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _))) _) (corrected_rate R m (j t))
  simpa only [g,u,avg_zero] using pass_average g u a1 a2 e

end Stagnation.All
