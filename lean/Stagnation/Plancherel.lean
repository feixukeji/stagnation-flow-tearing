import Stagnation.Scale
import Stagnation.Norm

/-! Partial Plancherel for real velocity and magnetic fields. -/
open Tearing MeasureTheory Set Filter Topology
open Stagnation.Wave
noncomputable section
namespace Stagnation.Slices

abbrev Raw := WithLp 2 (Field × Field)

def first : SpectrumSpace →L[ℝ] Positive :=
  (WithLp.fstL 2 ℝ CField CField).compLpL 2 μp

def second : SpectrumSpace →L[ℝ] Positive :=
  (WithLp.sndL 2 ℝ CField CField).compLpL 2 μp

theorem first_ae (u : SpectrumSpace) : ∀ᵐ k ∂μp, first u k = (u k).fst :=
  (WithLp.fstL 2 ℝ CField CField).coeFn_compLpL u
theorem second_ae (u : SpectrumSpace) : ∀ᵐ k ∂μp, second u k = (u k).snd :=
  (WithLp.sndL 2 ℝ CField CField).coeFn_compLpL u

theorem pair_norm (u : SpectrumSpace) : ‖u‖^2 = ‖first u‖^2 + ‖second u‖^2 := by
  rw [spec_sq,norm_sq,norm_sq,← integral_add (Lp.memLp _).norm.integrable_sq
    (Lp.memLp _).norm.integrable_sq]
  apply integral_congr_ae
  filter_upwards [first_ae u,second_ae u] with k a b
  rw [a,b,WithLp.prod_norm_sq_eq_of_L2]

def split : SpectrumSpace →L[ℝ] Positive × Positive := first.prod second

theorem split_bij : Function.Bijective split := by
  constructor
  · intro u v h
    have a : first u = first v := congrArg Prod.fst h
    have b : second u = second v := congrArg Prod.snd h
    have e := pair_norm (u-v)
    rw [map_sub,map_sub,a,b,sub_self,sub_self,norm_zero] at e
    norm_num at e
    exact sub_eq_zero.mp e
  rintro ⟨f,g⟩
  let i := (WithLp.prodContinuousLinearEquiv 2 ℝ CField CField).symm.toContinuousLinearMap
  let a := i.comp (ContinuousLinearMap.inl ℝ CField CField)
  let b := i.comp (ContinuousLinearMap.inr ℝ CField CField)
  let x := a.compLpL 2 μp f
  let y := b.compLpL 2 μp g
  have e : ∀ᵐ k ∂μp, (x+y : SpectrumSpace) k = WithLp.toLp 2 (f k,g k) := by
    filter_upwards [Lp.coeFn_add x y,a.coeFn_compLpL f,b.coeFn_compLpL g] with k h u v
    rw [h,Pi.add_apply,show x k = _ from u,show y k = _ from v]
    change i (f k,0) + i (0,g k) = _
    rw [← map_add]; simp [i]
  refine ⟨x+y,Prod.ext ?_ ?_⟩
  · change first (x+y) = f
    apply Lp.ext
    filter_upwards [e,first_ae (x+y)] with k h a
    rw [a,h]; rfl
  change second (x+y) = g
  apply Lp.ext
  filter_upwards [e,second_ae (x+y)] with k h a
  rw [a,h]; rfl

def splitEquiv : SpectrumSpace ≃L[ℝ] Positive × Positive :=
  ContinuousLinearEquiv.ofBijective split (LinearMap.ker_eq_bot.mpr split_bij.1)
    (LinearMap.range_eq_top.mpr split_bij.2)

def transform {S : ℝ} (hs : 0 < S) (t : ℝ) : Raw ≃L[ℝ] SpectrumSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Field Field).trans
    (((longitudinal hs t).prodCongr (longitudinal hs t)).trans splitEquiv.symm)

theorem split_transform {S : ℝ} (hs : 0 < S) (t : ℝ) (u : Raw) :
    (first (transform hs t u),second (transform hs t u)) =
      (longitudinal hs t u.fst,longitudinal hs t u.snd) :=
  splitEquiv.apply_symm_apply _

theorem plancherel {S : ℝ} (hs : 0 < S) (t : ℝ) (u : Raw) :
    ‖u‖^2 = 2 * (δ S * length t) * ‖transform hs t u‖^2 := by
  have a := split_transform hs t u
  have e : first (transform hs t u) = longitudinal hs t u.fst := congrArg Prod.fst a
  have f : second (transform hs t u) = longitudinal hs t u.snd := congrArg Prod.snd a
  rw [WithLp.prod_norm_sq_eq_of_L2,pair_norm,e,f,mul_add,
    longitudinal_norm hs t u.fst,longitudinal_norm hs t u.snd]

def includeData : Data →L[ℝ] Raw :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ Field Field).symm.toContinuousLinearMap).comp
    ((sol.subtypeL.prodMap sol.subtypeL).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ sol sol).toContinuousLinearMap)

theorem includeData_norm (v : Data) : ‖includeData v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem plancherel_data {S : ℝ} (hs : 0 < S) (t : ℝ) (v : Data) :
    ‖v‖^2 = 2 * (δ S * length t) * ‖transform hs t (includeData v)‖^2 := by
  rw [← plancherel,includeData_norm]
end Stagnation.Slices
