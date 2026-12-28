import Stagnation.Grow.Trace
import Stagnation.All.Potential

/-! Bounds on the form dual to a growing vector. For a flux of trace
one, the deviation from -1 is controlled by just the positive terms. -/
open Tearing MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow

def R (k : ℝ) (u : H1) := rest u + k^2*‖H1.toL2 u‖^2

theorem R_nn (k : ℝ) (u : H1) : 0 ≤ R k u :=
  add_nonneg (rest_nn u) (by positivity)

theorem R_eq (k : ℝ) (u : H1) : R k u = Qr k u + 2*(conj (p u)*A u).re := by
  rw [q_diagonal,R]; ring

def dual (k : ℝ) (u v : H1) :=
  Q k u v + conj (p v)*A u + conj (A v)*p u

theorem R_sub (k : ℝ) (u v : H1) (a : ℂ) :
    R k (u-a • v) = R k u - 2*(conj a * dual k u v).re + ‖a‖^2 * R k v := by
  have twice (z : ℂ) : (2:ℂ) * z.re = z + conj z := by
    apply Complex.ext <;> simp <;> ring
  have e : ∀ u, (R k u : ℂ) = Q k u u + conj (p u)*A u + conj (A u)*p u := by
    intro y
    rw [Qs_self,R_eq,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      twice, map_mul,starRingEnd_self_apply]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_sub,e,e,Complex.ofReal_mul,Complex.ofReal_ofNat,
    twice,Complex.ofReal_mul,e,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [dual,← inner_QOp,map_sub,map_smul,inner_sub_right,inner_smul_right,
    inner_sub_left,inner_smul_left,smul_eq_mul,map_mul,map_add,starRingEnd_self_apply]
  simp only [inner_QOp,Qs_conj]
  ring

theorem dual_le {B : ℝ} (hb : 0 < B) (k : ℝ) (u v : H1) (h : R k v ≤ B) :
    ‖dual k u v‖^2 ≤ B * R k u := by
  let a := dual k u v / (B:ℂ)
  have b : dual k u v = (B:ℂ)*a := (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')).symm
  have t := R_nn k (u-a • v)
  rw [R_sub,b,mul_left_comm,mul_comm (conj a),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul,Complex.ofReal_re] at t
  rw [b,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.le,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B*‖a‖^2),
    mul_nonneg hb.le t]

theorem dual_error {B : ℝ} (hb : 0 < B) (k : ℝ) (u v : H1)
    (h : R k v + ‖A v‖^2 ≤ B) :
    ‖Q k u v + conj (p v)*A u‖^2 ≤ 2*B*(R k u + ‖p u‖^2) := by
  have e : Q k u v + conj (p v)*A u = dual k u v - conj (A v)*p u := by
    rw [dual,add_sub_cancel_right]
  rw [e]
  have w := norm_sub_le (dual k u v) (conj (A v)*p u)
  rw [norm_mul,RCLike.norm_conj] at w
  linarith only [pow_le_pow_left₀ (norm_nonneg _) w 2,
    sq_nonneg (‖dual k u v‖-‖A v‖*‖p u‖),dual_le hb k u v (by linarith [sq_nonneg ‖A v‖]),
    mul_le_mul_of_nonneg_right (show ‖A v‖^2 ≤ B by linarith [R_nn k v]) (sq_nonneg ‖p u‖)]

theorem A_all : ∃ C ≥ 1, ∀ u : H1,
    ‖A u‖^2 ≤ C * (‖H1.d u‖^2 + ‖p u‖^2) := by
  let a := ‖H1.d θ‖+22
  let b := a*‖H1.d θ‖+‖A θ‖
  have ap : 0 < a := by unfold a; positivity
  have bp : 0 ≤ b := by unfold b; positivity
  refine ⟨1+2*a^2+2*b^2,by linarith [sq_nonneg a,sq_nonneg b],fun u => ?_⟩
  have m : ‖A (rem u)‖ ≤ a*‖H1.d (rem u)‖ := A_bound ⟨_,rem_mem u⟩
  have f : ‖H1.d (rem u)‖ ≤ ‖H1.d u‖ + ‖p u‖*‖H1.d θ‖ := by
    rw [rem,map_sub,map_smul]; exact (norm_sub_le _ _).trans (by rw [norm_smul])
  have g : ‖A u‖ ≤ a*‖H1.d u‖ + b*‖p u‖ := by
    have q := m.trans (mul_le_mul_of_nonneg_left f ap.le)
    rw [rem,map_sub,map_smul] at q
    have t := norm_le_norm_sub_add (A u) (p u • A θ)
    rw [norm_smul] at t
    unfold b
    linarith
  linarith only [pow_le_pow_left₀ (norm_nonneg _) g 2,sq_nonneg (a*‖H1.d u‖-b*‖p u‖),
    sq_nonneg (a*‖p u‖),sq_nonneg (b*‖H1.d u‖),sq_nonneg ‖p u‖,sq_nonneg ‖H1.d u‖]

theorem V_integrable : Integrable V μp := by
  have m := memLp_of_bound (K := 1)
    (show Continuous (fun x : ℝ => 1/(1+|x|)) from
      continuous_const.div (continuous_const.add continuous_abs)
        (fun x => (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)).ne'))
    (fun x hx => by rw [abs_of_nonneg hx,abs_of_pos (by positivity)]; field_simp; exact le_rfl)
  have i := (sq_intA m).const_mul 26000
  refine i.mono' V_cont.aestronglyMeasurable (ae_μp fun x hx => ?_)
  rw [Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,sq_abs,abs_of_pos hx,
    div_pow,one_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith [V_le hx.le,All.V_decay hx,mul_nonneg (abs_nonneg (V x)) (sq_nonneg (x-1))]

def potSize := ∫ x, |V x| ∂μp
theorem potSize_nn : 0 ≤ potSize := integral_nonneg fun _ => abs_nonneg _
theorem potential_bound (v : H1) {c : ℝ} (h : ∀ x > 0, ‖H1.f v x‖^2 ≤ c) :
    |Vq v| ≤ potSize * c := by
  rw [potSize,← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (V_integrable.abs.mul_const c) (ae_μp fun x hx => ?_)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

theorem test_bound : ∃ C ≥ 1, ∀ k m : ℝ, 0 < k → k ≤ m → ∀ hm : 0 < m,
    R k (H1.expE hm) + ‖A (H1.expE hm)‖^2 ≤ C * (1+m) := by
  obtain ⟨B,hB,b⟩ := A_all
  have h := potSize_nn
  refine ⟨2+potSize+2*B,by linarith,fun k m hk hkm hm => ?_⟩
  let v := H1.expE hm
  have t : p v = 1 := by simp [p_apply,v,H1.expE_f _ le_rfl]
  have f : ∀ x > 0, ‖H1.f v x‖^2 ≤ 1 := by
    intro x hx
    rw [H1.expE_f _ hx.le,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith))
  have u := (abs_le.mp (potential_bound v f)).1
  have y := b v
  rw [t,norm_one] at y
  change R k v + ‖A v‖^2 ≤ _
  rw [R_eq,t,map_one,one_mul,Qr]
  have z : nk2 k v ≤ m := by
    have g : ‖H1.toL2 v‖^2 = 1/(2*m) := by
      rw [L2.norm_sq,← (exp_w_int (by positivity : 0 < 2*m)).2]
      apply integral_congr_ae
      filter_upwards [H1.ae_eq v,ae_μp_pos] with x hv hx
      rw [hv,H1.expE_f _ hx.le,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have e : H1.d v = (-m:ℂ) • H1.toL2 v := by
      have q : (H1.d v : ℝ → ℂ) =ᵐ[μp] fun x => ((-m*Real.exp (-(m*x)):ℝ):ℂ) := H1.mk_d
      apply Lp.ext
      filter_upwards [q,Lp.coeFn_smul (-m:ℂ) (H1.toL2 v),H1.ae_eq v,ae_μp_pos]
        with x hq hs hv hx
      rw [hq,hs,Pi.smul_apply,hv,H1.expE_f _ hx.le]; push_cast; rfl
    rw [nk2,e,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,g]
    field_simp
    nlinarith
  have r : ‖H1.d v‖^2 ≤ m := (le_add_of_nonneg_right (by positivity)).trans z
  linarith only [z,y,u,Complex.re_le_norm (A v),sq_nonneg (‖A v‖-1),
    mul_le_mul_of_nonneg_left r (one_pos.trans_le hB).le,mul_nonneg h hm.le,hm]

end Stagnation.Grow
