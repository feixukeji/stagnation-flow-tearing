import Stagnation.Ground

/-! The neutral direction in H¹ and the free trace in the outer form. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation

def profile : H1 := H1.mk _ _ mem_G mem_dG fun x _ =>
  prim_cast (f := G) (fun t => by rw [dG_eq]; exact G_deriv t) dG_cont x

def slopeProfile : H1 := H1.mk _ _ mem_dG mem_ddG fun x _ =>
  prim_cast (f := deriv G) (fun t => by rw [ddG_eq]; exact G_second t) ddG_cont x

theorem profile_f {x : ℝ} (h : 0 ≤ x) : H1.f profile x = G x :=
  H1.mk_f (Complex.continuous_ofReal.comp G_cont).continuousOn h

theorem slopeProfile_f {x : ℝ} (h : 0 ≤ x) :
    H1.f slopeProfile x = Complex.ofReal (deriv G x) :=
  H1.mk_f (Complex.continuous_ofReal.comp dG_cont).continuousOn h

theorem profile_trace : H1.f profile 0 = 0 := by rw [profile_f le_rfl,G_zero]; simp
theorem slopeProfile_trace : H1.f slopeProfile 0 = 1 := by
  rw [slopeProfile_f le_rfl,dG_eq]; simp

theorem profile_d : H1.toL2 slopeProfile = H1.d profile := rfl

theorem profile_dd : H1.d slopeProfile = -mulL V (H1.toL2 profile) := by
  have a : (H1.d slopeProfile : ℝ → ℂ) =ᵐ[μp] fun x => Complex.ofReal (deriv (deriv G) x) :=
    H1.mk_d
  apply Lp.ext
  filter_upwards [a,H1.ae_eq profile,mulL_ae bddV (H1.toL2 profile),
    Lp.coeFn_neg (mulL V (H1.toL2 profile)),ae_μp_pos] with x ha hp hv hn hx
  rw [ha,hn,Pi.neg_apply,hv,hp,profile_f hx.le,V_mul x hx]
  push_cast; rfl

theorem profile_norm : ‖H1.toL2 profile‖^2 = J := by
  rw [H1.norm_toL2_sq,J]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [profile_f (le_of_lt hx), Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem Q_profile (k : ℝ) (u : H1) :
    Q k profile u = -conj (H1.f u 0) + (k:ℂ)^2 * ⟪H1.toL2 u,H1.toL2 profile⟫_ℂ := by
  have h := H1.ibp_inner slopeProfile u
  rw [profile_d,profile_dd,inner_neg_right,slopeProfile_trace,mul_one] at h
  unfold Q ipk
  rw [← h]; ring

theorem Q_self (k : ℝ) : Qr k profile = J*k^2 := by
  apply Complex.ofReal_injective
  rw [← Qs_self, Q_profile, profile_trace,inner_self_eq_norm_sq_to_K,← profile_norm]
  push_cast
  simp [mul_comm]

theorem Q_trace_cancel (u : H1) (hu : H1.f u 0 = 0) (a : ℂ) :
    Qr 0 (u + a • profile) = Qr 0 u := by
  have h := Q_profile 0 u
  have m := Q_profile 0 profile
  simp only [hu,profile_trace,map_zero,neg_zero,Complex.ofReal_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero] at h m
  have sym : Q 0 u profile = 0 := by
    have hh := congrArg (starRingEnd ℂ) h
    unfold Q ipk at hh ⊢
    simp only [map_add,map_sub,map_mul,map_pow,map_zero,inner_conj_symm,
      Complex.ofReal_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,add_zero,
      mulL_symm bddV] at hh ⊢
    exact hh
  apply Complex.ofReal_injective
  rw [← Qs_self,← Qs_self]
  have e : Q 0 (u+a • profile) (u+a • profile) =
      Q 0 u u + a*Q 0 profile u + conj a * Q 0 u profile + conj a*a*Q 0 profile profile := by
    simp only [Q,ipk,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
    ring
  simp [e,h,m,sym]

end Stagnation
