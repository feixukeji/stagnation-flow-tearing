import Stagnation.LineTest

/-! From distributions on ℝ to the concrete Sobolev model used for
the two parity problems. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ContDiff
noncomputable section
namespace Stagnation.Line

def primitive (g : LLn) (x : ℝ) : ℂ := ∫ t in (0:ℝ)..x, g t
theorem primitive_cont (g : LLn) : Continuous (primitive g) :=
  intervalIntegral.continuous_primitive (LLn.intInt g) _

def weak (f g : LLn) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, deriv φ x • f x + φ x • g x) = 0

theorem primitive_ibp (g : LLn) {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x, deriv φ x • primitive g x + φ x • g x) = 0 := by
  obtain ⟨R,hR,a⟩ := bounded_support hs
  obtain ⟨S,hS,b⟩ := bounded_support hs.deriv
  let r := max R S
  have hr : 0 < r := lt_max_of_lt_left hR
  have z : ∀ x, r ≤ |x| → φ x = 0 ∧ deriv φ x = 0 := fun x hx =>
    ⟨a x ((le_max_left _ _).trans hx), b x ((le_max_right _ _).trans hx)⟩
  have c := (contDiff_infty_iff_deriv.mp h).2.continuous
  have e := ftc_mul (U := fun x => (φ x : ℂ)) (V := primitive g)
    (u := fun x => Complex.ofReal (deriv φ x)) (v := g) (neg_le_self hr.le)
    (fun x _ => by
      rw [intervalIntegral.integral_ofReal,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => ((contDiff_infty_iff_deriv.mp h).1 s).hasDerivAt)
        (c.intervalIntegrable _ _)]
      push_cast; ring)
    (fun x _ => by
      unfold primitive
      rw [intervalIntegral.integral_add_adjacent_intervals (LLn.intInt _ _ _) (LLn.intInt _ _ _)])
    ((Complex.continuous_ofReal.comp c).intervalIntegrable _ _) (LLn.intInt _ _ _)
  rw [(z r (le_abs_self _)).1,(z (-r) (by rw [abs_neg]; exact le_abs_self _)).1,
      Complex.ofReal_zero,zero_mul,zero_mul,sub_zero,
      intervalIntegral.integral_of_le (neg_le_self hr.le)] at e
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-r) r)]
  · exact e.symm
  intro x hx
  have t : r ≤ |x| := le_of_not_gt fun p => hx ⟨(abs_lt.mp p).1,(abs_lt.mp p).2.le⟩
  rw [(z x t).1,(z x t).2,zero_smul,zero_smul,add_zero]

theorem to_H1R {f g : LLn} (w : weak f g) :
    ∃ u : H1R, H1R.toL u = f ∧ H1R.d u = g := by
  have hf := (LLn.memLp f).locallyIntegrable (by norm_num)
  have hg := (LLn.memLp g).locallyIntegrable (by norm_num)
  have hp := (primitive_cont g).locallyIntegrable (μ := volume)
  have h : ∃ c : ℂ, ∀ᵐ x ∂(volume : Measure ℝ), f x - primitive g x = c := by
    apply weak_constant (u := fun x => f x - primitive g x) (hf.sub hp)
    intro φ hc hs
    have c := (contDiff_infty_iff_deriv.mp hc).2.continuous
    have a := hf.integrable_smul_left_of_hasCompactSupport c hs.deriv
    have b := hp.integrable_smul_left_of_hasCompactSupport c hs.deriv
    have d := hg.integrable_smul_left_of_hasCompactSupport hc.continuous hs
    have e := w φ hc hs
    have e' := primitive_ibp g hc hs
    rw [integral_add a d] at e
    rw [integral_add b d] at e'
    simp_rw [smul_sub]
    rw [integral_sub a b]
    exact sub_eq_zero.mpr (add_right_cancel (e.trans e'.symm))
  obtain ⟨c,hc⟩ := h
  have m : WithLp.toLp 2 (f,g) ∈ H1Rsub := by
    refine ⟨c,?_⟩
    filter_upwards [hc] with x hx using sub_eq_iff_eq_add.mp hx
  exact ⟨⟨_,m⟩,rfl,rfl⟩

theorem test_lift {φ : ℝ → ℂ} (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ u : H1R, (H1R.toL u : ℝ → ℂ) =ᵐ[volume] φ ∧
      (H1R.d u : ℝ → ℂ) =ᵐ[volume] deriv φ := by
  have a : MemLp φ 2 volume := h.continuous.memLp_of_hasCompactSupport hs
  have c := (contDiff_infty_iff_deriv.mp h).2.continuous
  have b : MemLp (deriv φ) 2 volume := c.memLp_of_hasCompactSupport hs.deriv
  have m : WithLp.toLp 2 (a.toLp _,b.toLp _) ∈ H1Rsub := by
    refine ⟨φ 0,?_⟩
    filter_upwards [a.coeFn_toLp] with x hx
    change a.toLp _ x = φ 0 + ∫ t in (0:ℝ)..x, b.toLp _ t
    have e : ∫ t in (0:ℝ)..x, b.toLp _ t = ∫ t in (0:ℝ)..x, deriv φ t :=
      intervalIntegral.integral_congr_ae (b.coeFn_toLp.mono fun _ h _ => h)
    rw [hx,e,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => ((contDiff_infty_iff_deriv.mp h).1 s).hasDerivAt)
      (c.intervalIntegrable _ _)]
    abel
  exact ⟨⟨_,m⟩,a.coeFn_toLp,b.coeFn_toLp⟩

end Stagnation.Line
