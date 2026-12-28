import Stagnation.All.Differentiated

/-! Integration by parts for multipliers of size O(1 + 1/x) on the
Dirichlet subspace. Only the upper bound on the differential needs to
be integrable on the whole half-line. -/
open Set Filter Topology Tearing MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.All

def db (m n : ℝ → ℝ) (a : H1) (x : ℝ) :=
  n x * ‖H1.f a x‖^2 + 2*m x*(H1.f a x * conj (H1.d a x)).re

theorem db_ftc {m n : ℝ → ℝ} (d : ∀ x > 0, HasDerivAt m (n x) x)
    (cn : ContinuousOn n (Ioi 0)) (a : H1) {l r : ℝ} (hl : 0 < l) (h : l ≤ r) :
    IntervalIntegrable (db m n a) volume l r ∧
    (∫ x in l..r, db m n a x) = m r * ‖H1.f a r‖^2 - m l * ‖H1.f a l‖^2 := by
  have cm : ContinuousOn m (Icc l r) := fun x hx =>
    (d x (hl.trans_le hx.1)).continuousAt.continuousWithinAt
  have c := cn.mono (show Icc l r ⊆ Ioi 0 from fun _ hx => hl.trans_le hx.1)
  let v := fun x => conj (H1.d a x)*H1.f a x + conj (H1.f a x)*H1.d a x
  have iv : Integrable v μp :=
    ((H1.memLp_conj (L2.memLp _)).integrable_mul (H1.f_memLp a)).add
      ((H1.memLp_conj (H1.f_memLp a)).integrable_mul (L2.memLp _))
  have e := ftc_mul (U := fun x => (m x : ℂ)) (V := fun x => conj (H1.f a x) * H1.f a x)
    (u := fun x => (n x : ℂ)) (v := v) h
    (fun x hx => by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (cm.mono (Icc_subset_Icc_right hx.2)) (fun t ht => d t (hl.trans ht.1))]
      · push_cast; ring
      · exact (c.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable)
    (fun x hx => H1.sq_ftc a hl.le hx.1)
    (Complex.continuous_ofReal.comp_continuousOn (by rw [uIcc_of_le h]; exact c)).intervalIntegrable
    (intInt_sub iv hl.le (hl.trans_le h).le)
  let g := fun x => (n x : ℂ)*(conj (H1.f a x)*H1.f a x) + (m x:ℂ)*v x
  have ig : IntervalIntegrable g volume l r := by
    apply IntervalIntegrable.add
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le h]
      exact (Complex.continuous_ofReal.comp_continuousOn c).mul
        ((Complex.continuous_conj.comp (H1.f_continuous a)).mul (H1.f_continuous a)).continuousOn
    exact (intInt_sub iv hl.le (hl.trans_le h).le).continuousOn_mul
      (Complex.continuous_ofReal.comp_continuousOn (by rw [uIcc_of_le h]; exact cm))
  have eq : db m n a = fun x => (g x).re := by
    funext x
    simp only [db,g,v,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [eq]
  refine ⟨⟨ig.1.re,ig.2.re⟩,?_⟩
  have u : (∫ x in l..r, (g x).re) = (∫ x in l..r, g x).re := by
    rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
    exact integral_re ig.1
  rw [u]
  have z : ∀ w : ℂ, conj w * w = ((‖w‖^2:ℝ):ℂ) := by
    intro w; rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  unfold g
  rw [← e,z,z]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem singular_boundary {m : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (b : ∀ x > 0, |m x| ≤ C*(1+1/x)) (a : H10) {u : ℕ → ℝ}
    (hu : ∀ n, 0 < u n) (tu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => m (u n) * ‖H1.f a (u n)‖^2) atTop (𝓝 0) := by
  let f := (Ioi (0:ℝ)).indicator fun x => ‖H1.d a x‖^2
  have i : Integrable f volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    (L2.memLp _).norm.integrable_sq
  have c := intervalIntegral.continuous_primitive (fun _ _ => i.intervalIntegrable) 0
  have t : Tendsto (fun n => C*(u n+1)*(∫ x in (0:ℝ)..u n, f x)) atTop (𝓝 0) := by
    simpa using (((tu.add_const 1).const_mul C).mul ((c.tendsto 0).comp tu))
  refine squeeze_zero_norm (fun n => ?_) t
  have h := hu n
  have l := sq_le_of_H10 a h.le
  have e : ∫ x in Ioc (0:ℝ) (u n), ‖H1.d a x‖^2 = ∫ x in (0:ℝ)..u n, f x := by
    rw [intervalIntegral.integral_of_le h.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx =>
      (indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx.1) (fun x => ‖H1.d a x‖^2)).symm
  rw [e] at l
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul (b _ h) l (sq_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem singular_ibp {m n D : ℝ → ℝ} (d : ∀ x > 0, HasDerivAt m (n x) x)
    (cn : ContinuousOn n (Ioi 0)) {C : ℝ} (hc : 0 < C)
    (b : ∀ x > 0, |m x| ≤ C*(1+1/x)) (a : H10)
    (i : Integrable D μp) (e : ∀ x > 0, db m n a x ≤ D x) :
    0 ≤ ∫ x, D x ∂μp := by
  let u := fun j : ℕ => 1 / ((j:ℝ)+1)
  let v := fun j : ℕ => (j:ℝ)+1
  have p : ∀ j, 0 < u j := fun _ => by unfold u; positivity
  have l : ∀ j, 1 ≤ v j := fun j => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have tu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tv : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcov : AECover μp atTop (fun j => Ioc (u j) (v j)) :=
    (aecover_Ioi_of_Ioi tu).inter (aecover_Iic tv)
  have top : Tendsto (fun j => m (v j) * ‖H1.f a (v j)‖^2) atTop (𝓝 0) := by
    have g : Tendsto (fun j => 2*C*‖H1.f a (v j)‖^2) atTop (𝓝 0) := by
      simpa using (((H1.f_tendsto a).comp tv).norm.pow 2).const_mul (2*C)
    refine squeeze_zero_norm (fun j => ?_) g
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
    have q := one_pos.trans_le (l j)
    apply mul_le_mul_of_nonneg_right ((b _ q).trans ?_) (sq_nonneg _)
    nlinarith [(div_le_one q).mpr (l j)]
  have t := top.sub (singular_boundary hc b a p tu)
  rw [sub_zero] at t
  refine le_of_tendsto_of_tendsto t (hcov.integral_tendsto_of_countably_generated i)
    (Eventually.of_forall fun j => ?_)
  have h : u j ≤ v j := ((div_le_one (one_pos.trans_le (l j))).mpr (l j)).trans (l j)
  obtain ⟨g,k⟩ := db_ftc d cn a (p j) h
  dsimp only
  rw [← k,intervalIntegral.integral_of_le h,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_sub' (p j).le)]
  exact setIntegral_mono_on g.1 (i.mono_measure (Measure.restrict_mono (Ioc_sub' (p j).le) le_rfl))
    measurableSet_Ioc fun x hx => e x ((p j).trans hx.1)

end Stagnation.All
