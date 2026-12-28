import Stagnation.Complexify
import Tearing.WL1

/-! Real Plancherel theorem on the positive-frequency half-line. All
negative frequencies are determined by conjugation. -/
open Set MeasureTheory Filter Topology Tearing
open Stagnation.Wave
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Slices

abbrev Positive := Lp CField 2 μp

def positive : Transformed →L[ℝ] Positive := LpToLpRestrictCLM ℝ CField ℝ volume 2 (Ioi 0)
theorem positive_ae (u : Transformed) :
    (positive u : ℝ → CField) =ᵐ[μp] u := LpToLpRestrictCLM_coeFn ℝ _ u

theorem symm_iff (u : Transformed) : reflect u = flip CField u ↔
    ∀ᵐ k ∂(volume : Measure ℝ), conjF (u k) = u (-k) := by
  constructor
  · intro e
    filter_upwards [conjF.coeFn_compLpL u,flip_ae u] with k a b
    exact a.symm.trans ((congrArg (fun v : Transformed => v k) e).trans b)
  intro e
  apply Lp.ext
  filter_upwards [conjF.coeFn_compLpL u,flip_ae u,e] with k a b c
  exact a.trans (c.trans b.symm)

theorem pos_sq (u : Transformed) (h : reflect u = flip CField u) :
    ‖u‖^2 = 2*‖positive u‖^2 := by
  rw [norm_sq,norm_sq,integral_comp_neg_Ioi_aux u]
  have a : (∫ k in Ioi (0:ℝ), ‖u k‖^2) = ∫ k in Ioi (0:ℝ), ‖positive u k‖^2 := by
    apply integral_congr_ae
    filter_upwards [positive_ae u] with k e using by rw [e]
  have b : (∫ k in Ioi (0:ℝ), ‖u (-k)‖^2) = ∫ k in Ioi (0:ℝ), ‖u k‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ((symm_iff u).mp h)] with k e
    rw [← e,conjF_norm]
  rw [b,a,two_mul]
where
  integral_comp_neg_Ioi_aux (u : Transformed) : (∫ k, ‖u k‖^2) =
      (∫ k in Ioi (0:ℝ), ‖u k‖^2) + ∫ k in Ioi (0:ℝ), ‖u (-k)‖^2 := by
    rw [integral_comp_neg_Ioi (f := fun x => ‖u x‖^2), neg_zero,← integral_add_compl measurableSet_Ioi
      (Lp.memLp u).norm.integrable_sq,compl_Ioi]

theorem pos_extension (g : Positive) : ∃ f : Transformed,
    positive f = g ∧ reflect f = flip CField f := by
  let m : MemLp ((Ioi (0:ℝ)).indicator (g : ℝ → CField)) 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (Lp.memLp g)
  let v : Transformed := m.toLp _
  let j : Transformed := reflect v
  let f := v + flip CField j
  have a : ∀ᵐ k ∂μp, f k = g k ∧ f (-k) = conjF (g k) := by
    have w : (j : ℝ → CField) =ᵐ[volume] fun x => conjF (v x) := conjF.coeFn_compLpL v
    have e : ∀ᵐ k ∂(volume : Measure ℝ), f k = v k + conjF (v (-k)) := by
      filter_upwards [Lp.coeFn_add v (flip CField j),flip_ae j,ae_neg w] with k a b c
      unfold f
      rw [a,Pi.add_apply,b,c]
    have z : ∀ᵐ k ∂(volume : Measure ℝ), v k = (Ioi (0:ℝ)).indicator g k := m.coeFn_toLp
    filter_upwards [ae_restrict_of_ae e,ae_restrict_of_ae (ae_neg e),ae_restrict_of_ae z,
      ae_restrict_of_ae (ae_neg z),ae_μp_pos] with k h1 h2 h3 h4 hk
    rw [h1,h2,neg_neg,h3,h4,indicator_of_mem (mem_Ioi.mpr hk),
      indicator_of_notMem (show -k ∉ Ioi 0 from not_lt.mpr (neg_nonpos.mpr hk.le))]
    simp
  refine ⟨f,?_,(symm_iff _).mpr (ae_line ?_ ?_)⟩
  · apply Lp.ext
    filter_upwards [positive_ae f,a] with k h b using h.trans b.1
  · filter_upwards [a] with k b using by rw [b.1,b.2]
  filter_upwards [a] with k b using by rw [neg_neg,b.2,b.1,conjF_conj]

def positiveFT : Field →L[ℝ] Positive := positive.comp partialFT

theorem positive_norm (u : Field) : 2 * ‖positiveFT u‖^2 = ‖u‖^2 := by
  have h := pos_sq _ (partial_symm u)
  rw [partial_norm] at h
  exact h.symm

theorem positive_bij : Function.Bijective positiveFT := by
  constructor
  · intro u v h
    have e := positive_norm (u-v)
    rw [map_sub,h,sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero] at e
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e.symm))
  intro g
  obtain ⟨f,h,a⟩ := pos_extension g
  obtain ⟨u,e⟩ := partial_onto a
  exact ⟨u,by rw [positiveFT,ContinuousLinearMap.comp_apply,e,h]⟩

def positiveEquiv : Field ≃L[ℝ] Positive := ContinuousLinearEquiv.ofBijective positiveFT
  (LinearMap.ker_eq_bot.mpr positive_bij.1) (LinearMap.range_eq_top.mpr positive_bij.2)

end Stagnation.Slices
