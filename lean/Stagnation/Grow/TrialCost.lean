import Stagnation.Grow.Recovery
import Stagnation.Grow.UpperRoot

/-! Cost of the recovery trial and its limit. The mean normalization
need not be imposed when testing for a negative minimum. -/
open Tearing Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation.Grow
variable {P d k : ℝ} (L : Layer P)

theorem potential_trial (hd : 0 < d) :
    |Vq (recovery L d-profile)| ≤ 25600*d^2*J + 22*d*(remainderSize L weight d)^2 := by
  have n : ‖H1.toL2 (correction L d)‖^2 = d*(remainderSize L weight d)^2 := by
    rw [correction_norm L hd,mul_pow,Real.sq_sqrt hd.le]
  rw [mul_assoc 22,← n,← profile_norm,H1.norm_toL2_sq,H1.norm_toL2_sq,
    ← integral_const_mul,← integral_const_mul,← integral_add
      ((H1.f_memLp profile).norm.integrable_sq.const_mul _)
      ((H1.f_memLp (correction L d)).norm.integrable_sq.const_mul _),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (Vq_integrable _).norm
      (((H1.f_memLp _).norm.integrable_sq.const_mul _).add
      ((H1.f_memLp _).norm.integrable_sq.const_mul _)) (ae_μp fun x hx => ?_))
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_pow,abs_norm]
  have e : H1.f (recovery L d-profile) x =
      ((cut d x-1:ℝ):ℂ)*H1.f profile x + H1.f (correction L d) x := by
    rw [recovery,outerCut,dif_pos hd,H1.f_sub,H1.f_add,mulH_f (cut_smooth hd) _ hx.le]
    push_cast; ring
  rw [e]
  have a := norm_add_le (((cut d x-1:ℝ):ℂ)*H1.f profile x) (H1.f (correction L d) x)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at a
  have b := a.trans (add_le_add
    (mul_le_mul_of_nonneg_right (cut_diff hd hx) (norm_nonneg _)) le_rfl)
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) (abs_nonneg (V x))
  linarith only [c,mul_nonneg (abs_nonneg (V x))
    (sq_nonneg (d*x*‖H1.f profile x‖-‖H1.f (correction L d) x‖)),
    mul_le_mul_of_nonneg_right (All.V_decay hx) (by positivity : 0 ≤ d^2*‖H1.f profile x‖^2),
    mul_le_mul_of_nonneg_right (V_le hx.le) (sq_nonneg ‖H1.f (correction L d) x‖)]

theorem shift_profile (a : H1) : Qr 0 a = Qr 0 (a-profile) - 2*(p a).re := by
  have e : Q 0 (a-profile) (a-profile) = Q 0 a a - Q 0 profile a - Q 0 a profile +
      Q 0 profile profile := by
    simp only [← inner_QOp,map_sub,inner_sub_left,inner_sub_right]; ring
  rw [Qs_self,Qs_self,← Qs_conj 0 profile a,Q_profile,Q_profile,profile_trace] at e
  have h := congrArg Complex.re e
  simp [Complex.sub_re] at h
  rw [p_apply]; linarith

def fluxMajor (d r : ℝ) :=
  -2*L.p.re + (gradMajor L d)^2 + 25600*d*J + 22*(remainderSize L weight d)^2 +
    r^2*(‖H1.toL2 profile‖ + √d * remainderSize L weight d)^2

theorem flux_cost (hd : 0 < d) (k : ℝ) :
    Qr k (recovery L d) ≤ d*fluxMajor L d (k/√d) := by
  have s (v : H1) : Qr k v = Qr 0 v + k^2 * ‖H1.toL2 v‖^2 := by unfold Qr nk2; ring
  rw [s,shift_profile,recovery_trace L hd,Complex.re_ofReal_mul,fluxMajor,div_pow,
    Real.sq_sqrt hd.le,mul_add d,← mul_assoc d (k^2/d),mul_div_cancel₀ _ hd.ne']
  have v : Qr 0 (recovery L d-profile) =
      ‖H1.d (recovery L d-profile)‖^2 - Vq (recovery L d-profile) := by simp [Qr,nk2]
  rw [v]
  linarith only [gradient_trial L hd,(abs_le.mp (potential_trial L hd)).1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mass_trial L hd) 2) (sq_nonneg k)]

def major (l d k r : ℝ) :=
  fluxMajor L d r + l*‖L.w‖^2 + l^2*inertialMajor L d k + P*l*(viscMajor L d k)^2

theorem major_limit {ι : Type*} {F : Filter ι} {d k : ι → ℝ} {s : ℝ}
    (hd' : Tendsto d F (𝓝[>] 0)) (hk : Tendsto k F (𝓝 0))
    (hm : Tendsto (fun i => k i/√(d i)) F (𝓝 s)) (l : ℝ) :
    Tendsto (fun i => major L l (d i) (k i) (k i/√(d i))) F (𝓝 (L.cost l + J*s^2)) := by
  have hd := hd'.mono_right nhdsWithin_le_nhds
  have w (m : ℝ → ℝ) (a : Tendsto (remainderSize L m) (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun i => remainderSize L m (d i)) F (𝓝 0) := a.comp hd'
  have u := w weight (rem_small L)
  have v := w slope (remD_small L)
  have g : Tendsto (fun i => gradMajor L (d i)) F (𝓝 ‖L.g‖) := by
    simpa only [gradMajor,Real.sqrt_zero,mul_zero,zero_mul,zero_add] using
      (((hd.sqrt.const_mul 11).mul_const ‖H1.toL2 profile‖).add
        ((v.add (hd.mul u)).add_const ‖L.g‖))
  have r := ((hd.sqrt.mul u).const_add ‖H1.toL2 profile‖).pow 2
  rw [Real.sqrt_zero,zero_mul,add_zero,profile_norm] at r
  have f := ((((g.pow 2).const_add (-2*L.p.re)).add
    ((hd.const_mul 25600).mul_const J)).add ((u.pow 2).const_mul 22)).add ((hm.pow 2).mul r)
  have a := (hd.mul_const (vsize L)).add_const ‖L.q‖
  have b := (a.pow 2).add ((hk.pow 2).mul_const ((vsize L)^2))
  have c := ((hd.mul (hk.pow 2)).mul_const (vsize L)).add
    ((((hd.pow 2).mul a).add ((hd.pow 2).mul_const ‖L.q‖)).add_const ‖L.r‖)
  have z := ((f.add_const (l*‖L.w‖^2)).add (b.const_mul (l^2))).add ((c.pow 2).const_mul (P*l))
  simp only [mul_zero,zero_mul,zero_add,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at z
  unfold Layer.cost
  convert z using 2
  all_goals first | rfl | ring

end Stagnation.Grow
