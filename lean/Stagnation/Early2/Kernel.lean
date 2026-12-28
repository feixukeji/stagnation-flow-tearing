import Stagnation.All.High

/-! Exponential tests in the material coordinate. The moments are
bounded directly, without integrals of fractional powers. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Early2
variable {k m x A : ℝ}

def E (m : ℝ) : H1 := if h : 0 < m then H1.expE h else 0
def e (m : ℝ) := H1.toL2 (E m)
def mean (m : ℝ) (v : L2) := (m:ℂ)*⟪e m,v⟫_ℂ

theorem E_f (hm : 0 < m) (hx : 0 ≤ x) :
    H1.f (E m) x = (Real.exp (-(m*x)):ℂ) := by rw [E,dif_pos hm,H1.expE_f hm hx]

theorem E_zero (hm : 0 < m) : H1.f (E m) 0 = 1 := by simp [E_f hm le_rfl]

theorem e_ae (hm : 0 < m) :
    ∀ᵐ x ∂μp, e m x = (Real.exp (-(m*x)):ℂ) := by
  filter_upwards [ae_μp_pos,H1.ae_eq (E m)] with x hx h using h.trans (E_f hm hx.le)

theorem e_le (hm : 0 < m) : ∀ᵐ x ∂μp, ‖e m x‖ ≤ 1 := by
  filter_upwards [e_ae hm,ae_μp_pos] with x h hx
  rw [h,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hm hx).le)

theorem e_sq (hm : 0 < m) : ‖e m‖^2 = 1/(2*m) := by
  rw [e,E,dif_pos hm]; exact Grow.exp_mass _

theorem E_phys (hm : 0 < m) : nk2 m (E m) = m := by rw [E,dif_pos hm]; exact Grow.exp_phys _

theorem E_dx (hm : 0 < m) : H1.d (E m) = (-m:ℂ) • e m := by
  have h : (H1.d (E m) : ℝ → ℂ) =ᵐ[μp]
      fun x => ((-m*Real.exp (-(m*x)):ℝ):ℂ) := by
    rw [E,dif_pos hm]; exact H1.mk_d
  apply Lp.ext
  filter_upwards [h,e_ae hm,Lp.coeFn_smul (-m:ℂ) (e m)] with x a b c
  rw [a,c,Pi.smul_apply,b]; push_cast; rfl

theorem mean_trace (hm : 0 < m) (a : H1) :
    ⟪e m,H1.d a⟫_ℂ = mean m (H1.toL2 a) - trace a := by
  have h := H1.ibp_inner a (E m)
  rw [E_dx hm,E_zero hm,map_one,one_mul,inner_smul_left,map_neg,Complex.conj_ofReal] at h
  unfold mean trace e at *
  linear_combination h

structure Narrow (k m : ℝ) : Prop where
  pos : 0 < k
  lo : 1 ≤ m*k^2
  hi : m*k^2 ≤ 2

theorem Narrow.mp (h : Narrow k m) : 0 < m :=
  pos_of_mul_pos_left (one_pos.trans_le h.lo) (sq_nonneg _)

theorem Narrow.norm (h : Narrow k m) : ‖e m‖ ≤ k := by
  have q := h.mp
  apply le_of_sq_le_sq _ h.pos.le
  rw [e_sq q,div_le_iff₀ (by positivity)]
  linarith [h.lo]

theorem Narrow.poly (h : Narrow k m) (hx : 0 < x) :
    (1+x/k^2)^2 * Real.exp (-(m*x)) ≤ 16*Real.exp (-(m/2*x)) := by
  have p := h.pos
  have q := h.mp
  have a : x/k^2 ≤ m*x := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h.lo hx.le]
  have i : 1+x/k^2 ≤ 4*Real.exp (m*x/4) := by linarith [Real.add_one_le_exp (m*x/4)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) i 2)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  norm_num; ring_nf

theorem Narrow.average (h : Narrow k m) {u : L2} {z : ℂ} (ha : 0 ≤ A)
    (b : ∀ᵐ x ∂μp, ‖u x-z‖ ≤ A*(1+x/k^2)^2) :
    ‖mean m u-z‖ ≤ 32*A := by
  have p := h.mp
  obtain ⟨i,a⟩ := exp_w_int p
  obtain ⟨j,c⟩ := exp_w_int (half_pos p)
  have ie : Integrable (fun x => u x * conj (e m x)) μp :=
    (L2.memLp u).integrable_mul (H1.memLp_conj (L2.memLp _))
  have t : mean m u-z = m * ∫ x, (u x-z)*(Real.exp (-(m*x)):ℂ) ∂μp := by
    have l : Integrable (fun x => u x * (Real.exp (-(m*x)):ℂ)) μp :=
      ie.congr (by filter_upwards [e_ae p] with x hx; rw [hx,Complex.conj_ofReal])
    simp_rw [sub_mul]
    erw [integral_sub l (i.ofReal.const_mul z),integral_const_mul,integral_complex_ofReal,a]
    have y : ⟪e m,u⟫_ℂ = ∫ x, u x * (Real.exp (-(m*x)):ℂ) ∂μp := by
      rw [L2.inner_eq]
      apply integral_congr_ae
      filter_upwards [e_ae p] with x hx; rw [hx,Complex.conj_ofReal]
    rw [mean,y]; push_cast
    have := Complex.ofReal_ne_zero.mpr p.ne'
    field_simp
  rw [t,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  have l := norm_integral_le_of_norm_le (μ := μp)
    (f := fun x => (u x-z)*(Real.exp (-(m*x)):ℂ)) (j.const_mul (A*16)) (by
      filter_upwards [b,ae_μp_pos] with x g hx
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_right g (Real.exp_pos _).le).trans
        (by linarith only [mul_le_mul_of_nonneg_left (h.poly hx) ha]))
  rw [integral_const_mul,c] at l
  exact (mul_le_mul_of_nonneg_left l p.le).trans_eq (by field_simp; ring)

theorem Narrow.field (h : Narrow k m) (s : ℝ) :
    ‖Comoving.field s (e m)‖ ≤ 2*β*k^3 := by
  have p := h.pos
  have q := h.mp
  have v := β_pos
  have a : ‖e (m/2)‖ ≤ k := by
    apply le_of_sq_le_sq _ p.le
    rw [e_sq (half_pos q),div_le_iff₀ (by positivity)]; linarith only [h.lo]
  refine le_trans (b := 2*β*k^2*‖e (m/2)‖) ?_
    ((mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by ring))
  apply L2.norm_le_of_ae (by positivity)
  filter_upwards [ae_μp_pos,e_ae q,e_ae (half_pos q),field_value s (e m)] with x hx b c d
  rw [d,b,c,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le]
  have l : x ≤ 2*k^2 * Real.exp (m*x/2) := by
    linarith only [mul_le_mul_of_nonneg_right h.lo hx.le,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (m*x/2)) (sq_nonneg k),sq_nonneg k]
  refine (mul_le_mul_of_nonneg_right
    ((field_near s hx).trans (mul_le_mul_of_nonneg_left l v.le)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc β,mul_assoc,← Real.exp_add,show m*x/2 + -(m*x) = -(m/2*x) by ring]
  ring

end Stagnation.Early2
