import Stagnation.Grow.Error
import Stagnation.All.Coordinates

/-! Energy comparison when returning to sheet coordinates after a
short frozen interval. The mass coefficient decreases. -/
open Tearing Set Filter Topology MeasureTheory Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Grow
variable {t d k : ℝ}

def reset (t : ℝ) (U : HH) : HH :=
  HH.mk (All.back t (HH.p1 U)) ⟨All.back t (HH.x U), by
    change p (All.back t (HH.x U)) = 0
    rw [All.trace_back]; exact mem_H10.mp (HH.x_mem U)⟩

theorem back_norm (t k : ℝ) (u : H1) :
    r t*nk2 (k*r t) (All.back t u) = ‖H1.d u‖^2 + k^2*r t^4*‖H1.toL2 u‖^2 := by
  rw [nk2,mul_add,All.back_dx,All.back_val,rescale_sq (inv_pos.mpr (r_pos t)),div_inv_eq_mul]
  ring

theorem phys_reset (t k : ℝ) (U : HH) : r t * phys (k*r t) (reset t U) ≤ phys k U := by
  have a (u : H1) : r t * nk2 (k*r t) (All.back t u) ≤ nk2 k u := by
    rw [back_norm,nk2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (r_pos _).le (r_le _))) (sq_nonneg _))
  rw [phys,mul_add]
  exact add_le_add (a (HH.p1 U)) (a (HH.x U))

theorem pot_drift (ht : 0 ≤ t) (u : H1) :
    Vq u - r t * Vq (All.back t u) ≤ 3500000*t*‖All.weight (H1.toL2 u)‖^2 := by
  let v := H1.toL2 u
  let f := fun s => (⟪v,All.pot s v⟫_ℂ).re
  have c : Continuous f := Complex.continuous_re.comp
    (continuous_const.inner (All.pot_cont.clm_apply continuous_const))
  have d (s : ℝ) (hs : 0 < s) : HasDerivAt f (⟪v,All.potD s v⟫_ℂ).re s := by
    have h := (hasDerivAt_const s v).inner ℂ
      (hd_clm (All.pot_deriv hs) (hasDerivAt_const s v))
    simp only [inner_zero_left,zero_add,map_zero,add_zero] at h
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  have a : Vq u = f 0 := by
    unfold f v
    rw [← All.mul_q,show All.q 0 = V by funext x; simp [All.q,r0],inner_V_self,Complex.ofReal_re]
  rw [a,All.back_V]
  change f 0 - f t ≤ 3500000*t*‖All.weight v‖^2
  rcases ht.eq_or_lt with rfl|ht
  · simp
  obtain ⟨s,hs,e⟩ := exists_deriv_eq_slope f ht c.continuousOn
    (fun s hs => (d s hs.1).differentiableAt.differentiableWithinAt)
  have l := (abs_le.mp (All.weighted_pair v (fun _ h => All.qdot_weight s h)
    (All.potD_ae s v))).1
  rw [← (d s hs.1).deriv,e,sub_zero,le_div_iff₀ ht] at l
  linarith

theorem reset_energy (ht : 0 ≤ t) (hd : d ∈ Ioc (0:ℝ) 1) (k : ℝ) (U : HH) :
    r t * E (k*r t) (reset t U) ≤ E k U + 21000000*t*budget k d U := by
  have a (k : ℝ) (U : HH) : E k U = phys k U - Vq (HH.p1 U) := by
    rw [E,phys,Qr]; ring
  rw [a,a,show HH.p1 (reset t U) = All.back t (HH.p1 U) from rfl]
  linarith only [phys_reset t k U,pot_drift ht (HH.p1 U),
    mul_le_mul_of_nonneg_left (weight_budget hd k U) ht]

theorem reset_coord {d' : ℝ} (ht : 0 ≤ t) (hd : d ∈ Ioc (0:ℝ) 1) (hd' : d' ∈ Icc d (2*d))
    {B : ℝ} (hb : 1 ≤ B) (b : ∀ u, ‖A u‖^2 ≤ B*(‖H1.d u‖^2+‖p u‖^2))
    (k : ℝ) (U : HH) :
    r t*(‖coord d' (reset t U)‖^2/d') ≤ 2*N k d U + 8*B*(d*budget k d U) := by
  let u := HH.p1 U
  let a := All.back t u
  have dp := hd.1
  have p' := dp.trans_le hd'.1
  have rp := r_pos t
  have bp := one_pos.trans_le hb
  have q : p a = p u := All.trace_back t u
  have m : ‖p u‖^2/d ≤ N k d U := by
    rw [N_eq k dp]
    unfold u
    linarith [rest_nn (HH.p1 U),nk2_nonneg k (HH.x U),
      show 0 ≤ k^2*‖H1.toL2 (HH.p1 U)‖^2+d*‖A (HH.p1 U)‖^2 by positivity]
  have j : r t*‖p a‖^2/d' ≤ N k d U := by
    rw [q]
    refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) (r_le _))
      p'.le).trans ?_
    exact (div_le_div_of_nonneg_left (sq_nonneg _) dp hd'.1).trans m
  have v : r t * ‖A a‖^2 ≤ B * (2*budget k d U) := by
    have z : r t * ‖H1.d a‖^2 = ‖H1.d u‖^2 := All.back_dx _ _
    have s := b a
    rw [q] at s
    have e : ‖H1.d u‖^2 ≤ budget k d U :=
      (pow_le_pow_left₀ (norm_nonneg _) (nd k u) 2).trans (budget_parts hd k U).1
    have t' : ‖p u‖^2 ≤ budget k d U := (budget_parts hd k U).2.2.2
    refine (mul_le_mul_of_nonneg_left s rp.le).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ bp.le
    linarith [mul_le_of_le_one_left (sq_nonneg ‖p u‖) (r_le t)]
  have w := norm_add_le (p a) ((d':ℂ)*A a)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p'.le] at w
  have h : ‖coord d' (reset t U)‖^2 ≤ 2*(‖p a‖^2 + d'^2*‖A a‖^2) := by
    change ‖p a+(d':ℂ)*A a‖^2 ≤ _
    linarith only [pow_le_pow_left₀ (norm_nonneg _) w 2,sq_nonneg (‖p a‖ - d'*‖A a‖)]
  rw [← mul_div_assoc,div_le_iff₀ p']
  rw [div_le_iff₀ p'] at j
  have x := mul_le_mul hd'.2 v (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h rp.le,j,mul_le_mul_of_nonneg_left x p'.le]

theorem reset_bounds :
    ∃ C ≥ 1, ∀ {ε L : ℝ}, 0 < ε → ε ≤ 1 → 0 < L →
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 (L*d^2), ∀ d' ∈ Icc d (2*d), ∀ k : ℝ, ∀ U,
        N (k*r t) d' (reset t U) ≤ C*N k d U ∧
        r t*E (k*r t) (reset t U) ≤ E k U + ε*N k d U := by
  obtain ⟨B,hB,b⟩ := budget_compare
  obtain ⟨D,hD,a⟩ := A_all
  have bp := one_pos.trans_le hB
  have p := one_pos.trans_le hD
  refine ⟨8+16*D*B,by linarith [mul_pos p bp],?_⟩
  intro ε L he h1 hl
  have q : Continuous (fun d : ℝ => L*d^2) := by fun_prop
  filter_upwards [Ioc_mem_nhdsGT one_pos,Ioc_mem_nhdsGT
    (show 0 < ε/(21000000*L*B) by positivity),
    mem_nhdsWithin_of_mem_nhds (q.continuousAt.eventually (gt_mem_nhds
      (show L*(0:ℝ)^2 < 1/2 by norm_num)))] with d hd v f
  intro t ht d' hd' k U
  have dp := hd.1
  have t0 := ht.1
  have l := (b _ hd k U).1
  have y := budget_nn dp k U
  have m := N_nn k dp U
  have g := (le_div_iff₀ (by positivity)).mp v.2
  have w : r t*E (k*r t) (reset t U) ≤ E k U + ε*N k d U := by
    refine (reset_energy t0 hd _ _).trans (add_le_add le_rfl ?_)
    linarith only [mul_le_mul_of_nonneg_right ht.2 y,mul_le_mul_of_nonneg_right g m,
      mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 21000000*L*d)]
  refine ⟨?_,w⟩
  have r1 : 1/2 ≤ r t := by
    have h := (abs_le.mp (rpow_change ht.1 1)).1
    norm_num at h; linarith [ht.2]
  have u := mul_le_mul_of_nonneg_right r1 (N_nn (k*r t) (dp.trans_le hd'.1) (reset t U))
  have j := reset_coord t0 hd hd' hD a k U
  rw [N] at u ⊢
  have e := (abs_le.mp (E_abs k dp U)).2
  unfold N at j e w l m ⊢
  linarith only [u,w,j,e,mul_le_mul_of_nonneg_left l p.le,mul_le_mul_of_nonneg_right h1 m]

end Stagnation.Grow
