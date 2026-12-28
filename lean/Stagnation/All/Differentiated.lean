import Stagnation.All.Hardy

/-! The spatial derivative of V and its behavior under dilation. -/
open Set Filter Topology Tearing MeasureTheory
open Stagnation.Comoving
noncomputable section
namespace Stagnation.All

def Vx (x : ℝ) := z x / x

theorem G_lower' {x : ℝ} (hx : 0 ≤ x) : x ≤ (1+x^2)*G x := by
  let b := fun u : ℝ => u/(1+u^2)
  have d : ∀ t, HasDerivAt b ((1-t^2)/(1+t^2)^2) t := fun t => by
    refine ((hasDerivAt_id' t).div ((hd_sq t).const_add 1) (by positivity)).congr_deriv ?_
    ring
  have h := comparison_G (fun t => (G_deriv t).fun_sub (d t))
    (by simp [b]) (fun t _ => by
      unfold b
      field_simp
      nlinarith [sq_nonneg t]) hx
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (sub_nonneg.mp h)

theorem V_near {x : ℝ} (hx : 0 < x) : |2-V x| ≤ x^2 := by
  have h := G_pos hx
  rw [V,if_neg hx.ne',logD,dG_eq,abs_le]
  constructor <;> field_simp <;> linarith [G_lower' hx.le,G_small hx.le,mul_nonneg (sq_nonneg x) h.le]

theorem z_near {x : ℝ} (hx : 0 < x) : |z x| ≤ 23*x^2 := by
  rw [show z x = (V x-1)*(2-V x)-x^2*V x by unfold z; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x)]
  have b : |V x-1| ≤ 12 := by
    linarith [V_le hx.le,abs_sub (V x) 1,abs_one (α := ℝ)]
  linarith only [mul_le_mul b (V_near hx) (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left (V_le hx.le) (sq_nonneg x)]

theorem Vx_bound {x : ℝ} (hx : 0 < x) : |Vx x| ≤ 13000 := by
  rw [Vx,abs_div,abs_of_pos hx,div_le_iff₀ hx]
  rcases le_total x 1 with h|h
  · nlinarith [z_near hx]
  linarith [z_bound hx]

theorem V_even (x : ℝ) : V (-x) = V x := by
  by_cases h : x = 0
  · simp [h]
  rw [V,V,if_neg (neg_ne_zero.mpr h),if_neg h,logD,logD,dG_eq,dG_eq,G_odd]
  ring

theorem Vx_cont : Continuous Vx := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl|h
  · change Tendsto Vx (𝓝 0) (𝓝 (Vx 0))
    rw [show Vx 0 = 0 by simp [Vx]]
    have a : Tendsto (fun t : ℝ => 23*|t|) (𝓝 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).abs.const_mul 23)
    refine squeeze_zero_norm (fun t => ?_) a
    rcases eq_or_ne t 0 with rfl|ht
    · simp [Vx]
    have e : z |t| = z t := by
      rcases le_total 0 t with p|p
      · rw [abs_of_nonneg p]
      rw [abs_of_nonpos p,z,z,V_even,neg_sq]
    rw [Real.norm_eq_abs,Vx,abs_div,div_le_iff₀ (abs_pos.mpr ht),← e,mul_assoc,← sq]
    exact z_near (abs_pos.mpr ht)
  exact z_cont.continuousAt.div continuousAt_id h

theorem Vx_d {x : ℝ} (hx : 0 < x) :
    HasDerivAt Vx ((zz x-z x)/x^2) x := by
  refine ((z_deriv hx).div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  field_simp

theorem Vx_lip {x : ℝ} (hx : 0 < x) : x * |(zz x-z x)/x^2| ≤ 21000000 := by
  rw [abs_div,abs_of_nonneg (sq_nonneg x),← mul_div_assoc,div_le_iff₀ (by positivity)]
  have l : |(1-2*(V x-1)-x^2)-1| ≤ 24+x^2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (V_le hx.le)).1,(abs_le.mp (V_le hx.le)).2,sq_nonneg x]
  have z1 : |z x| ≤ 13000*x := by
    rcases le_total x 1 with b|b
    · nlinarith [z_near hx]
    linarith [z_bound hx]
  have v1 : x*|V x| ≤ 13000 := by
    rcases le_total x 1 with h|h
    · nlinarith [V_le hx.le]
    linarith [V_decay hx,mul_le_mul_of_nonneg_right (show x ≤ x^2 by nlinarith) (abs_nonneg (V x))]
  rw [show zz x-z x = ((1-2*(V x-1)-x^2)-1)*z x - 2*x^2*V x by unfold zz; ring]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hx.le).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (sq_nonneg x)]
  have zx : x*|z x| ≤ 1700000 := by
    rcases le_total x 1 with p|p
    · nlinarith [z_bound hx]
    linarith [z_decay hx,mul_le_mul_of_nonneg_right (show x ≤ x^2 by nlinarith) (abs_nonneg (z x))]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l (abs_nonneg (z x))) hx.le,
    mul_le_mul_of_nonneg_left z1 hx.le,mul_le_mul_of_nonneg_left zx (sq_nonneg x),
    mul_le_mul_of_nonneg_left v1 (sq_nonneg x),sq_nonneg x]

def q (s x : ℝ) := r s^2 * V (r s*x)
def qx (s x : ℝ) := r s^3 * Vx (r s*x)
def qdot (s x : ℝ) := -r s^4 * (2*V (r s*x)+z (r s*x))

theorem q_bound (s : ℝ) {x : ℝ} (hx : 0 < x) : |q s x| ≤ 11 := by
  rw [q,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (r_pos _).le (r_le _))).trans
    (V_le (mul_pos (r_pos _) hx).le)

theorem qx_bound (s : ℝ) {x : ℝ} (hx : 0 < x) : |qx s x| ≤ 13000 := by
  rw [qx,abs_mul,abs_of_pos (pow_pos (r_pos _) _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (r_pos _).le (r_le _))).trans
    (Vx_bound (mul_pos (r_pos _) hx))

theorem qdot_bound (s : ℝ) {x : ℝ} (hx : 0 < x) : |qdot s x| ≤ 13022 := by
  have p := mul_pos (r_pos s) hx
  rw [qdot,abs_mul,abs_neg,abs_of_pos (pow_pos (r_pos _) _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (r_pos _).le (r_le _))).trans
    ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [V_le p.le,z_bound p]

theorem qC1 (s : ℝ) : C1b (q s) (qx s) := by
  have c : Continuous (q s) := continuous_const.mul
    (V_cont.comp (continuous_const.mul continuous_id))
  have d : Continuous (qx s) := continuous_const.mul
    (Vx_cont.comp (continuous_const.mul continuous_id))
  refine ⟨BddM.of_continuous c ⟨11,fun _ h => q_bound s h⟩,
    BddM.of_continuous d ⟨13000,fun _ h => qx_bound s h⟩,c,d,fun x hx => ?_⟩
  refine (((V_deriv (mul_pos (r_pos s) hx)).comp x
    ((hasDerivAt_id' x).const_mul (r s))).const_mul (r s^2)).congr_deriv ?_
  unfold qx Vx
  ring

theorem mul_q (s : ℝ) : mulL (q s) = pot s := by
  ext u
  filter_upwards [mulL_ae (qC1 s).bm u,pot_ae s u] with x h l using h.trans l.symm

theorem qx_cont : Continuous (fun s => mulL (qx s)) := by
  have b : BddM Vx := BddM.of_continuous Vx_cont ⟨13000,fun _ hx => Vx_bound hx⟩
  have l : Continuous (fun s => mulL (scaled Vx s)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    have c : Tendsto (fun s => 21000000*|s-t|) (𝓝 t) (𝓝 0) := by
      simpa using (((tendsto_id (x := 𝓝 t)).sub_const t).abs.const_mul 21000000)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) c
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply L2.norm_le_of_ae (by positivity)
    rw [sub_apply]
    filter_upwards [Lp.coeFn_sub (mulL (scaled Vx s) v) (mulL (scaled Vx t) v),
      mulL_ae (scaled_bdd b Vx_cont s) v,mulL_ae (scaled_bdd b Vx_cont t) v,ae_μp_pos]
        with x a h k hx
    rw [a,Pi.sub_apply,h,k,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have d := fun u => (Vx_d (mul_pos (Real.exp_pos (-u)) hx)).comp u
      (((hasDerivAt_id' u).fun_neg.exp).mul_const x)
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := fun u => scaled Vx u x) (fun u _ => (d u).differentiableAt)
      (C := 21000000) (fun u _ => by
        have e : deriv (fun t => scaled Vx t x) u = _ := (d u).deriv
        rw [e,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
          abs_neg,abs_one,mul_one,abs_of_pos hx,mul_comm]
        exact Vx_lip (mul_pos (Real.exp_pos _) hx)) (mem_univ t) (mem_univ s)
  have m : Continuous (fun s => ((r s^3:ℝ):ℂ) • mulL (scaled Vx (time s))) :=
    (Complex.continuous_ofReal.comp (r_cont.pow 3)).smul (l.comp time_cont)
  refine m.congr ?_
  intro s
  ext u
  rw [smul_apply]
  filter_upwards [mulL_ae (qC1 s).bm' u,Lp.coeFn_smul ((r s^3:ℝ):ℂ)
    (mulL (scaled Vx (time s)) u),mulL_ae (scaled_bdd b Vx_cont (time s)) u] with x h a c
  rw [a,Pi.smul_apply,smul_eq_mul,h,c,qx,Complex.ofReal_mul,mul_assoc]
  rfl

end Stagnation.All
