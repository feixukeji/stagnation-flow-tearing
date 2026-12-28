import Stagnation.Grow.LayerLimit

/-! Retain the sharp constant on the shrinking interval by replacing
the flux there by its value at the right endpoint. This avoids extracting
a second, outer, weak limit. -/
open Tearing MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation.Grow

theorem flat_exists (u : H1) {r : ℝ} (hr : 0 < r) :
    ∃ v : H1, (∀ x ≥ 0, H1.f v x = H1.f u (max r x)) ∧
      ‖H1.d u - H1.d v‖^2 + ‖H1.d v‖^2 = ‖H1.d u‖^2 := by
  let f := fun x => H1.f u (max r x)
  let g := (Ioi r).indicator (H1.d u : ℝ → ℂ)
  have cf : Continuous f := (H1.f_continuous u).comp (continuous_const.max continuous_id)
  have mf : MemLp f 2 μp := by
    have a := memLp_indicator_of_bdd (X := r) (v := fun _ => H1.f u r)
      aestronglyMeasurable_const (fun _ _ => le_rfl)
    have b := (H1.f_memLp u).indicator (measurableSet_Ioi (a := r)).nullMeasurableSet
    refine (a.add b).ae_eq ?_
    filter_upwards [ae_μp_pos] with x hx
    rcases le_or_gt x r with h|h
    · simp [f,h,hx,not_lt.mpr h,max_eq_left h]
    simp [f,h,not_le.mpr h,max_eq_right h.le]
  have mg : MemLp g 2 μp := (L2.memLp _).indicator measurableSet_Ioi.nullMeasurableSet
  have e : ∀ x > 0, f x = f 0 + ∫ t in (0:ℝ)..x, g t := by
    intro x hx
    unfold f g
    rw [max_eq_left hr.le,intervalIntegral.integral_of_le hx.le,
      setIntegral_indicator measurableSet_Ioi,
      show Ioc (0:ℝ) x ∩ Ioi r = Ioc r x from by
        ext t; simp; intro _ h; exact hr.trans h]
    rcases le_total x r with h|h
    · rw [max_eq_left h,Ioc_eq_empty (not_lt.mpr h),setIntegral_empty,add_zero]
    rw [max_eq_right h,← intervalIntegral.integral_of_le h,← H1.f_sub_eq u hr.le hx.le]
    abel
  let v := H1.mk f g mf mg e
  refine ⟨v,fun x hx => H1.mk_f cf.continuousOn hx,?_⟩
  have de : (H1.d v : ℝ → ℂ) =ᵐ[μp] g := H1.mk_d
  rw [L2.norm_sq,L2.norm_sq,L2.norm_sq,← integral_add (sq_intA (L2.memLp _))
    (sq_intA (L2.memLp _))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (H1.d u) (H1.d v),de] with x a b
  simp only [Pi.add_apply,a,Pi.sub_apply,b]
  by_cases h : x ∈ Ioi r <;> simp [g,h]

theorem flat_potential {u v : H1} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ≥ 0, H1.f v x = H1.f u (max r x)) {M : ℝ}
    (b : ∀ x ∈ Icc 0 r, ‖H1.f u x‖^2 ≤ M) : Vq u - Vq v ≤ 22*M*r := by
  let f := (Ioc 0 r).indicator (fun _ => 22*M)
  have i : Integrable f μp :=
    (show Integrable f volume from (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by simp))).integrableOn
  have e : (∫ x, f x ∂μp) = 22*M*r := by
    rw [μp]
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right Ioc_sub,
      ← intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  unfold Vq
  rw [← integral_sub (Vq_integrable _) (Vq_integrable _),← e]
  refine integral_mono_ae ((Vq_integrable _).sub (Vq_integrable _)) i (ae_μp fun x hx => ?_)
  simp only [Pi.sub_apply,h x hx.le,f]
  rcases le_or_gt x r with l|l
  · rw [max_eq_left l,indicator_of_mem (show x ∈ Ioc 0 r from ⟨hx,l⟩)]
    have z (y : ℝ) (hy : y ∈ Icc 0 r) : |V x * ‖H1.f u y‖^2| ≤ 11*M := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg ‖H1.f u y‖)]
      exact mul_le_mul (V_le hx.le) (b y hy) (sq_nonneg _) (by norm_num)
    linarith [(abs_le.mp (z x ⟨hx.le,l⟩)).2,(abs_le.mp (z r ⟨hr.le,le_rfl⟩)).1]
  rw [max_eq_right l.le,indicator_of_notMem (notMem_Ioc l),sub_self]

theorem local_derivative :
    ∃ B ≥ 1, ∀ u : H1, ∀ r > 0, ∀ M ≥ 0, (∀ x ∈ Icc 0 r, ‖H1.f u x‖^2 ≤ M) →
      ∃ v : H1, (∀ x ∈ Icc 0 r, H1.f v x = p v) ∧
        ‖H1.d u-H1.d v‖^2 ≤ Qr 0 u + 22*M*r + 2*√M*√(B*(‖H1.d u‖^2+M)) := by
  obtain ⟨B,hB,est⟩ := A_all
  refine ⟨B,hB,fun u r hr M hm b => ?_⟩
  obtain ⟨v,h,e⟩ := flat_exists u hr
  refine ⟨v,fun x hx => by rw [p_apply,h x hx.1,h 0 le_rfl,max_eq_left hx.2,max_eq_left hr.le],?_⟩
  have m : ‖p v‖^2 ≤ M := by
    rw [p_apply,h 0 le_rfl,max_eq_left hr.le]; exact b r ⟨hr.le,le_rfl⟩
  have a : ‖A v‖ ≤ √(B*(‖H1.d u‖^2+M)) := by
    apply Real.le_sqrt_of_sq_le
    exact (est v).trans (mul_le_mul_of_nonneg_left
      (add_le_add (by linarith [sq_nonneg ‖H1.d u-H1.d v‖]) m) (by linarith))
  have g := Complex.re_le_norm (conj (p v)*A v)
  rw [norm_mul,RCLike.norm_conj] at g
  have z := g.trans (mul_le_mul (Real.le_sqrt_of_sq_le m) a (norm_nonneg _) (Real.sqrt_nonneg _))
  have q := q_diagonal 0 v
  have w := flat_potential hr h b
  simp only [Qr,nk2,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,add_zero] at q ⊢
  linarith only [e,q,w,z,rest_nn v]

theorem rest_err (u : H1) : Qr 0 (err u) = rest u := by
  have a : rest (err u) = rest u := by
    have t : rem (err u) = rem u + (-A u) • profile := by
      simp [rem,err]; abel
    rw [rest,t]; exact Q_trace_cancel _ (mem_H10.mp (rem_mem u)) _
  rw [q_diagonal,a]
  have z : A (err u) = 0 := by simp [err]
  simp [z]

theorem local_flat {d C B : ℝ} (hd : 0 < d) (hc : 0 ≤ C)
    (u : H1) (h : ‖p u‖^2 ≤ d^2*C) (e : ‖H1.d (err u)‖^2 ≤ d*C)
    (hB : ∀ u : H1, ∀ r > 0, ∀ M ≥ 0, (∀ x ∈ Icc 0 r, ‖H1.f u x‖^2 ≤ M) →
      ∃ v : H1, (∀ x ∈ Icc 0 r, H1.f v x = p v) ∧
        ‖H1.d u-H1.d v‖^2 ≤ Qr 0 u + 22*M*r + 2*√M*√(B*(‖H1.d u‖^2+M)))
    (bp : 0 ≤ B) :
    let m := 2*(d*C + √d*C)
    ∃ v : H1, (∀ x ∈ Icc 0 (√d), H1.f v x = p v) ∧
      ‖rescale d (H1.d (err u)-H1.d v)‖^2 ≤ rest u/d + 22*m*√d + 2*√m*√(B*(C+m)) := by
  intro m
  have mp : 0 ≤ m := by unfold m; positivity
  have z : p (err u) = p u := by simp [err]
  have b : ∀ x ∈ Icc 0 (√d), ‖H1.f (err u) x‖^2 ≤ d*m := by
    intro x hx
    have a := H1.f_sub_zero_le (err u) hx.1
    rw [← p_apply,z] at a
    have f := pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [mul_pow,Real.sq_sqrt hx.1] at f
    have g := f.trans (mul_le_mul hx.2 e (sq_nonneg _) (Real.sqrt_nonneg _))
    have t := norm_le_norm_sub_add (H1.f (err u) x) (p u)
    unfold m
    linarith only [g,h,pow_le_pow_left₀ (norm_nonneg _) t 2,
      sq_nonneg (‖H1.f (err u) x-p u‖-‖p u‖)]
  obtain ⟨v,f,y⟩ := hB (err u) (√d) (by positivity) _ (by positivity) b
  refine ⟨v,f,?_⟩
  rw [rescale_sq hd]
  rw [rest_err] at y
  have w : √(B*(‖H1.d (err u)‖^2+d*m)) ≤ √d*√(B*(C+m)) := by
    rw [← Real.sqrt_mul hd.le]
    exact Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left e bp])
  have h' := y.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 2*√(d*m))))
  rw [Real.sqrt_mul hd.le] at h'
  have l : 2*(√d*√m)*(√d*√(B*(C+m))) = d*(2*√m*√(B*(C+m))) := by
    linear_combination 2*√m*√(B*(C+m)) * Real.sq_sqrt hd.le
  rw [l] at h'
  rw [div_le_iff₀ hd]
  field_simp
  linarith only [h']

end Stagnation.Grow
