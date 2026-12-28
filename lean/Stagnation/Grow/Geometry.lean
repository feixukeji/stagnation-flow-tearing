import Stagnation.Grow.Size

/-! Energy geometry in the growing band. All quantities `N`, `phys` and
`E` are quadratic, and the estimates include vectors of zero norm. -/
open Tearing Set
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow

variable {d k : ℝ}

theorem phys_nn (k : ℝ) (U : HH) : 0 ≤ phys k U :=
  add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _)

theorem N_smul (k d : ℝ) (a : ℂ) (U : HH) :
    N k d (a • U) = ‖a‖^2 * N k d U := by
  have e : E k (a • U) = ‖a‖^2 * E k U := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,← pair_self,← pair_self,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [pair,map_smul,inner_smul_left,inner_smul_right]; ring
  rw [N,e,map_smul,norm_smul,mul_pow,N]; ring

theorem N_parallelogram (k d : ℝ) (U V : HH) :
    N k d (U+V) + N k d (U-V) = 2*(N k d U + N k d V) := by
  have e : E k (U+V) + E k (U-V) = 2*(E k U + E k V) := by
    apply Complex.ofReal_injective
    push_cast
    simp only [← pair_self,pair,map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,
      inner_sub_right]; ring
  simp only [N,map_add,map_sub]
  linear_combination e + (1/d) * parallelogram_law_with_norm ℂ (coord d U) (coord d V)

theorem N_sub (k : ℝ) (hd : 0 < d) (U V : HH) :
    N k d (U-V) ≤ 2*(N k d U + N k d V) := by
  rw [← N_parallelogram]
  exact le_add_of_nonneg_left (N_nn k hd _)

theorem N_add (k : ℝ) (hd : 0 < d) (U V : HH) :
    N k d (U+V) ≤ 2*(N k d U + N k d V) := by
  rw [← N_parallelogram]
  exact le_add_of_nonneg_right (N_nn k hd _)

theorem pair_le (k : ℝ) (hd : 0 < d) (U V : HH) :
    ‖pair k U V‖^2 ≤ 4*N k d U*N k d V := by
  have e (a : ℂ) : 2*(conj a*pair k U V).re ≤ 2*(N k d U + ‖a‖^2*N k d V) := by
    have u := (abs_le.mp (E_abs k hd (U-a • V))).1
    have v := (abs_le.mp (E_abs k hd (U-(-a) • V))).2
    rw [neg_smul,sub_neg_eq_add] at v
    have t : E k (U+a • V) = E k U + 2*(conj a*pair k U V).re + ‖a‖^2*E k V := by
      simpa only [neg_smul,sub_neg_eq_add,map_neg,neg_mul,Complex.neg_re,mul_neg,norm_neg]
        using E_sub k U V (-a)
    rw [t] at v
    rw [E_sub] at u
    have w := N_parallelogram k d U (a • V)
    rw [N_smul] at w
    have := N_nn k hd U
    have := N_nn k hd V
    linarith [show 0 ≤ ‖a‖^2*N k d V by positivity]
  have h (x : ℝ) : x*‖pair k U V‖^2 ≤ N k d U + x^2*‖pair k U V‖^2*N k d V := by
    have z := e (x * pair k U V)
    rw [map_mul,Complex.conj_ofReal,mul_assoc,mul_comm (conj _),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,Complex.ofReal_re,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at z
    linarith
  rcases (N_nn k hd V).eq_or_lt with z|z
  · by_contra! h'
    rw [← z,mul_zero] at h'
    have v := h ((N k d U+1)/‖pair k U V‖^2)
    rw [← z,mul_zero,div_mul_cancel₀ _ h'.ne'] at v
    linarith
  have a := h (1/(2*N k d V))
  field_simp at a
  linarith

theorem N_input : ∃ C ≥ 1, ∀ k ∈ Ioc (0:ℝ) 1, ∀ d ∈ Ioc (0:ℝ) 1, ∀ U : HH,
    k*d*N k d U ≤ C * phys k U := by
  obtain ⟨B,hB,b⟩ := A_all
  have pv := potSize_nn
  refine ⟨1+potSize+2+4*B,by linarith,fun k hk d hd U => ?_⟩
  have kp := hk.1
  have dp := hd.1
  have bp := one_pos.trans_le hB
  let a := HH.p1 U
  have v := phys_nn k U
  have y : ‖H1.d a‖^2 ≤ phys k U := by
    unfold phys
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ k^2*‖H1.toL2 a‖^2)).trans
      (le_add_of_nonneg_right (nk2_nonneg _ _))
  have t : ∀ x ≥ 0, ‖H1.f a x‖^2 ≤ phys k U / k := by
    intro x hx
    rw [le_div_iff₀ kp]
    have z := mul_le_mul_of_nonneg_right (H1.f_norm_sq_le a hx) kp.le
    refine le_trans ?_ (show nk2 k a ≤ phys k U from le_add_of_nonneg_right (nk2_nonneg _ _))
    unfold nk2
    linarith [sq_nonneg (‖H1.d a‖-k*‖H1.toL2 a‖)]
  have m := (le_div_iff₀ kp).mp (show ‖p a‖^2 ≤ _ from t 0 le_rfl)
  have j : k * ‖A a‖^2 ≤ 2*B*phys k U := by
    linarith [mul_le_mul_of_nonneg_left (b a) kp.le,
      mul_le_mul_of_nonneg_left m bp.le,mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (sq_nonneg _) hk.2).trans y) bp.le]
  have l : k * ‖coord d U‖^2 ≤ (2+4*B)*phys k U := by
    have f := norm_add_le (p a) ((d:ℂ)*A a)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg dp.le] at f
    have g : ‖coord d U‖ ≤ ‖p a‖+‖A a‖ :=
      f.trans (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hd.2))
    linarith only [j,m,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) g 2) kp.le,
      mul_nonneg kp.le (sq_nonneg (‖p a‖-‖A a‖))]
  have n := (abs_le.mp (potential_bound a (fun x hx => t x hx.le))).1
  rw [← mul_div_assoc,← neg_div,div_le_iff₀ kp] at n
  have r : k * E k U ≤ (1+potSize) * phys k U := by
    rw [show E k U = phys k U - Vq a by unfold E phys Qr a; ring]
    linarith [mul_le_of_le_one_left v hk.2]
  rw [N, mul_add (k*d),show k*d*(‖coord d U‖^2/d) = k*‖coord d U‖^2 by field_simp]
  linarith [mul_le_mul_of_nonneg_left r dp.le,
    mul_le_of_le_one_left (show 0 ≤ (1+potSize)*phys k U by positivity) hd.2]

theorem negative_visible {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∃ B > 0, ∀ d ∈ Ioc (0:ℝ) δ, ∀ k : ℝ, ∀ U : HH,
      c * N k d U ≤ -E k U → N k d U ≤ B*d*phys k U := by
  obtain ⟨C,hC,e⟩ := err_bound
  have g : 0 < ‖H1.d profile‖ := by
    rw [← profile_d]
    apply norm_pos_iff.mpr
    intro h
    have q := H1.toL2_injective (h.trans (map_zero H1.toL2).symm)
    have := slopeProfile_trace
    simp [q] at this
  let b := c^2*‖H1.d profile‖^2
  have bp : 0 < b := by unfold b; positivity
  have cp := one_pos.trans_le hC
  refine ⟨min 1 (b/(16*C)),lt_min one_pos (by positivity),16/b,by positivity,?_⟩
  intro d hd k U h
  have dp := hd.1
  have d1 := (le_min_iff.mp hd.2).1
  have d2 := (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hd.2).2
  let u := HH.p1 U
  have v := N_nn k dp U
  have r : rest u + ‖p u‖^2/d ≤ N k d U := by
    rw [N_eq k dp]
    unfold u
    linarith [nk2_nonneg k (HH.x U),show 0 ≤ d*‖A (HH.p1 U)‖^2 by positivity,
      show 0 ≤ k^2*‖H1.toL2 (HH.p1 U)‖^2 by positivity]
  have a : c * N k d U ≤ 2 * (‖p u‖ * ‖A u‖) := by
    have y := Complex.re_le_norm (conj (p u)*A u)
    rw [norm_mul,RCLike.norm_conj] at y
    change _ ≤ -(Qr k u + _) at h
    rw [q_diagonal] at h
    linarith [rest_nn u,nk2_nonneg k (HH.x U),show 0 ≤ k^2*‖H1.toL2 u‖^2 by positivity]
  have s : ‖p u‖^2 ≤ N k d U*d := (div_le_iff₀ dp).mp (by linarith [rest_nn u])
  have m : c^2 * N k d U ≤ 4*d*‖A u‖^2 := by
    rcases v.eq_or_lt with z|z
    · rw [← z,mul_zero]; positivity
    apply le_of_mul_le_mul_right _ z
    linarith only [pow_le_pow_left₀ (by positivity) a 2,
      mul_le_mul_of_nonneg_right s (sq_nonneg ‖A u‖)]
  have q : ‖H1.d (err u)‖^2 ≤ C*N k d U := by
    apply (e u).trans (mul_le_mul_of_nonneg_left _ cp.le)
    exact le_trans (add_le_add le_rfl ((le_div_iff₀ dp).mpr
      (mul_le_of_le_one_right (sq_nonneg _) d1))) r
  have f : ‖A u‖*‖H1.d profile‖ ≤ ‖H1.d (err u)‖ + ‖H1.d u‖ := by
    rw [← norm_smul,← map_smul,err,map_sub,norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  have t : ‖H1.d u‖^2 ≤ phys k U :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ k^2*‖H1.toL2 u‖^2)).trans
      (le_add_of_nonneg_right (nk2_nonneg _ _))
  have w : ‖A u‖^2 * ‖H1.d profile‖^2 ≤ 2*(C*N k d U + phys k U) := by
    linarith only [q,t,pow_le_pow_left₀ (by positivity) f 2,
      sq_nonneg (‖H1.d (err u)‖-‖H1.d u‖)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ bp]
  unfold b at *
  linarith only [mul_le_mul_of_nonneg_right m (sq_nonneg ‖H1.d profile‖),
    mul_le_mul_of_nonneg_left w dp.le,mul_le_mul_of_nonneg_right d2 v]

end Stagnation.Grow
