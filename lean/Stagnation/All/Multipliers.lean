import Stagnation.All.Potential

/-! Operator norm differentiability of the scaled potential on L². -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.All

theorem bddZ : BddM z := BddM.of_continuous z_cont ⟨13000, fun _ h => z_bound h⟩

theorem scaled_z_d {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun u => scaled z u x) (-zz (Real.exp (-t)*x)) t := by
  have p := mul_pos (Real.exp_pos (-t)) hx
  refine ((z_deriv p).comp t (((hasDerivAt_id' t).fun_neg.exp).mul_const x)).congr_deriv ?_
  field_simp

theorem scaled_V_d {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun u => scaled V u x) (-scaled z t x) t := by
  have p := mul_pos (Real.exp_pos (-t)) hx
  refine ((V_deriv p).comp t (((hasDerivAt_id' t).fun_neg.exp).mul_const x)).congr_deriv ?_
  unfold scaled
  field_simp

theorem scaled_z_lip {x : ℝ} (hx : 0 < x) (s t : ℝ) :
    |scaled z s x - scaled z t x| ≤ 2100000 * |s-t| := by
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun u => scaled z u x) (fun u _ => (scaled_z_d hx u).differentiableAt)
    (C := 2100000) (fun u _ => by
      rw [(scaled_z_d hx u).deriv,Real.norm_eq_abs,abs_neg]
      exact zz_bound (mul_pos (Real.exp_pos _) hx)) (mem_univ t) (mem_univ s)

theorem scaled_V_remainder {x : ℝ} (hx : 0 < x) (s t : ℝ) :
    |scaled V s x - scaled V t x + (s-t)*scaled z t x| ≤ 2100000 * |s-t|^2 := by
  let f := fun u => scaled V u x + u * scaled z t x
  have d (u : ℝ) : HasDerivAt f (-scaled z u x + scaled z t x) u :=
    ((scaled_V_d hx u).fun_add ((hasDerivAt_id' u).mul_const _)).congr_deriv (by ring)
  have h := (convex_uIcc t s).norm_image_sub_le_of_norm_deriv_le (f := f)
    (fun u _ => (d u).differentiableAt) (C := 2100000*|s-t|) (fun u hu => by
      rw [(d u).deriv,Real.norm_eq_abs,← sub_eq_neg_add,abs_sub_comm]
      refine (scaled_z_lip hx u t).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rcases le_total t s with b|b
      · rw [uIcc_of_le b] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1),abs_of_nonneg (sub_nonneg.mpr b)]
        exact sub_le_sub_right hu.2 _
      rw [uIcc_of_ge b] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2),abs_of_nonpos (sub_nonpos.mpr b)]
      linarith [hu.1]) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← sq] at h
  refine le_trans (le_of_eq ?_) h
  unfold f
  congr 1; ring

theorem scaled_z_cont : Continuous (fun t => mulL (scaled z t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have c : Tendsto (fun s => 2100000*|s-t|) (𝓝 t) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 t)).sub_const t).abs.const_mul 2100000)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) c
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply L2.norm_le_of_ae (by positivity)
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (mulL (scaled z s) v) (mulL (scaled z t) v),
    mulL_ae (scaled_bdd bddZ z_cont s) v,mulL_ae (scaled_bdd bddZ z_cont t) v,ae_μp_pos]
      with x a h k hx
  rw [a,Pi.sub_apply,h,k,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (scaled_z_lip hx s t) (norm_nonneg _)

theorem scaled_V_deriv (t : ℝ) :
    HasDerivAt (fun u => mulL (scaled V u)) (-mulL (scaled z t)) t := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun s => 2100000*|s-t|) (𝓝[≠] t) (𝓝 0) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds
      (s := {t}ᶜ) (tendsto_id (x := 𝓝 t))).sub_const t).abs.const_mul 2100000)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ne : s-t ≠ 0 := sub_ne_zero.mpr hs
  rw [slope_def_module,sub_neg_eq_add]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply L2.norm_le_of_ae (by positivity)
  rw [add_apply,smul_apply,sub_apply]
  let a := mulL (scaled V s) v
  let b := mulL (scaled V t) v
  filter_upwards [Lp.coeFn_add ((s-t)⁻¹ • (a-b)) (mulL (scaled z t) v),
    Lp.coeFn_smul (s-t)⁻¹ (a-b),Lp.coeFn_sub a b,
    mulL_ae (scaled_bdd bddV V_cont s) v,mulL_ae (scaled_bdd bddV V_cont t) v,
    mulL_ae (scaled_bdd bddZ z_cont t) v,ae_μp_pos] with x a1 a2 a3 h1 h2 h3 hx
  dsimp only [a,b] at a1 a2 a3
  rw [a1,Pi.add_apply,a2,Pi.smul_apply,a3,Pi.sub_apply,h1,h2,h3,Complex.real_smul,
    ← sub_mul,← mul_assoc,← add_mul,← Complex.ofReal_sub,← Complex.ofReal_mul,
    ← Complex.ofReal_add,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show (s-t)⁻¹*(scaled V s x-scaled V t x)+scaled z t x =
    (scaled V s x-scaled V t x+(s-t)*scaled z t x)/(s-t) by field_simp,
    abs_div,div_le_iff₀ (abs_pos.mpr ne),mul_assoc,← sq]
  exact scaled_V_remainder hx s t

def pot (s : ℝ) := r s ^ 2 • mulL (scaled V (time s))
def potD (s : ℝ) := (-2*r s ^ 4) • mulL (scaled V (time s)) -
    r s ^ 4 • mulL (scaled z (time s))

theorem pot_cont : Continuous pot := by
  have a : Continuous (fun t => mulL (scaled V t)) :=
    continuous_iff_continuousAt.mpr fun t => (scaled_V_deriv t).continuousAt
  exact (r_cont.pow 2).smul (a.comp time_cont)

theorem potD_cont : Continuous potD := by
  have a : Continuous (fun t => mulL (scaled V t)) :=
    continuous_iff_continuousAt.mpr fun t => (scaled_V_deriv t).continuousAt
  exact ((continuous_const.mul (r_cont.pow 4)).smul (a.comp time_cont)).sub
    ((r_cont.pow 4).smul (scaled_z_cont.comp time_cont))

theorem pot_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt pot (potD s) s := by
  have dt : HasDerivAt time (r s^2) s := by
    have u : 0 < 1+2*s := by positivity
    have d := (((((hasDerivAt_id' s).const_mul 2).const_add 1).log u.ne').div_const 2)
    refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hs] with v hv
      simp [time,max_eq_left (le_of_lt hv)]
    field_simp
    linarith [dilation_rate hs.le]
  have dr : HasDerivAt r (-(r s)^3) s := dt.fun_neg.exp.congr_deriv (by unfold r; ring)
  refine ((dr.pow 2).smul ((scaled_V_deriv _).scomp s dt)).congr_deriv ?_
  simp only [potD,Pi.pow_apply,Function.comp_apply,smul_neg,smul_smul]
  module

theorem pot_ae (s : ℝ) (u : L2) :
    ∀ᵐ x ∂μp, pot s u x = ((r s^2 * V (r s*x) : ℝ) : ℂ)*u x := by
  rw [pot,smul_apply]
  filter_upwards [Lp.coeFn_smul (r s^2) (mulL (scaled V (time s)) u),
    mulL_ae (scaled_bdd bddV V_cont _) u] with x a b
  rw [a,Pi.smul_apply,b,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  rfl

theorem pot_sym (s : ℝ) (u v : L2) : ⟪pot s u,v⟫_ℂ = ⟪u,pot s v⟫_ℂ := by
  rw [L2.inner_eq,L2.inner_eq]
  apply integral_congr_ae
  filter_upwards [pot_ae s u,pot_ae s v] with x a b
  rw [a,b,map_mul,Complex.conj_ofReal]; ring

end Stagnation.All
