import Stagnation.Coercivity
import Tearing.OuterE

/-! Outer boundary problem at fixed positive wave number. Adaptation of
Tearing/OuterE.lean (Apache 2.0) using the new coercivity theorem. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- operator representing `Q` -/
def QOp (k : ℝ) : H1 →L[ℂ] H1 := LapOp k - (H1.toL2).adjoint.comp ((mulL V).comp H1.toL2)

theorem inner_QOp (k : ℝ) (ψ χ : H1) : ⟪χ, QOp k ψ⟫ = Q k ψ χ := by
  simp only [QOp, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
    inner_LapOp, ContinuousLinearMap.adjoint_inner_right, Q]

theorem Qs_conj (k : ℝ) (ψ χ : H1) : conj (Q k ψ χ) = Q k χ ψ := by
  simp only [Q, map_sub, ipk_conj, inner_conj_symm]
  rw [mulL_symm bddV]

/-- The data of the outer solution: `e(0) = 1`, `e₁ = e'`, `e₁' = (k² - V) e`, `e` real. -/
structure OuterSol (k : ℝ) (e e1 : H1) : Prop where
  e0 : H1.f e 0 = 1
  h1 : H1.toL2 e1 = H1.d e
  h2 : H1.d e1 = (k:ℂ) ^ 2 • H1.toL2 e - mulL V (H1.toL2 e)
  re : ∀ x, 0 ≤ x → (H1.f e x).im = 0
  re1 : ∀ x, 0 ≤ x → (H1.f e1 x).im = 0

theorem Qs_J (k : ℝ) (ψ χ : H1) : Q k (H1.J ψ) χ = conj (Q k ψ (H1.J χ)) := by
  have hJ : ∀ u v : H1, ⟪H1.d v, H1.d (H1.J u)⟫ = conj ⟪H1.d (H1.J v), H1.d u⟫ := by
    intro u v
    rw [L2.inner_eq, L2.inner_eq, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [H1.J_d u, H1.J_d v] with x a b
    rw [a, b]; simp
  have hJ0 : ∀ u : H1, (H1.toL2 (H1.J u) : ℝ → ℂ) =ᵐ[μp] fun x => conj (H1.toL2 u x) := by
    intro u
    filter_upwards [H1.ae_eq (H1.J u), H1.ae_eq u, ae_μp_pos] with x a b h
    rw [a, b, H1.J_f u h.le]
  have hJ1 : ∀ u v : H1, ⟪H1.toL2 v, H1.toL2 (H1.J u)⟫ = conj ⟪H1.toL2 (H1.J v), H1.toL2 u⟫ := by
    intro u v
    rw [L2.inner_eq, L2.inner_eq, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [hJ0 u, hJ0 v] with x a b
    rw [a, b]; simp
  have hJ2 : ∀ u v : H1, ⟪H1.toL2 v, mulL V (H1.toL2 (H1.J u))⟫ =
      conj ⟪H1.toL2 (H1.J v), mulL V (H1.toL2 u)⟫ := by
    intro u v
    rw [mulL_add_inner bddV, mulL_add_inner bddV, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [hJ0 u, hJ0 v] with x a b
    rw [a, b]; simp
  simp only [Q, ipk, map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal, hJ, hJ1, hJ2]

theorem Qs_zero_unique {k : ℝ} (hk : 0 < k) {e e' : H1} (h0 : H1.f e 0 = H1.f e' 0)
    (h : ∀ v : H10, Q k e v = 0) (h' : ∀ v : H10, Q k e' v = 0) : e = e' := by
  have hm : e - e' ∈ H10 := by rw [mem_H10, H1.f_sub, h0, sub_self]
  have h1 := h ⟨e - e', hm⟩
  have h2 := h' ⟨e - e', hm⟩
  have h3 : Q k (e - e') (e - e') = 0 := by
    rw [← inner_QOp, map_sub, inner_sub_right, inner_QOp, inner_QOp, h1, h2, sub_zero]
  rw [Qs_self] at h3
  have h4 : Qr k (e - e') = 0 := by exact_mod_cast h3
  have h5 := Qr_coercive hk ⟨e - e', hm⟩
  have h6 := nk2_ge (k := k) (e - e')
  have hC := (by norm_num : (0:ℝ)<11)
  have h7 : 0 < k ^ 2 / (k ^ 2 + 11) := by positivity
  have h8 : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
  simp only at h5
  rw [h4] at h5
  have h9 : nk2 k (e - e') ≤ 0 := by nlinarith [nk2_nonneg k (e - e')]
  have h10 : ‖e - e'‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖e - e'‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h10 (sq_nonneg _))))

theorem exists_outer {k : ℝ} (hk : 0 < k) : ∃ e e1 : H1, OuterSol k e e1 := by
  have hC := (by norm_num : (0:ℝ)<11)
  obtain ⟨D, hD0, hD, -⟩ := constrained_solution (QOp k) (H1.ev 0) (fun u => ‖u‖)
    (fun u => norm_nonneg u) one_pos (fun u => by rw [one_mul])
    (c := k ^ 2 / (k ^ 2 + 11) * min 1 (k ^ 2))
    (mul_pos (by positivity) (lt_min one_pos (by positivity)))
    (fun u hu => by
      rw [inner_QOp, Qs_self, Complex.norm_real]
      refine le_trans ?_ (le_abs_self _)
      refine le_trans ?_ (Qr_coercive hk ⟨u, hu⟩)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (nk2_ge u) (by positivity))
    (Ua := H1.expE one_pos)
  set e : H1 := H1.expE one_pos + D with he
  have e0 : H1.f e 0 = 1 := by
    have : H1.f D 0 = 0 := hD0
    rw [he, H1.f_add, this, H1.expE_f one_pos le_rfl]; simp
  have hw : ∀ v : H10, Q k e v = 0 := fun v => by rw [← inner_QOp]; exact hD v v.2
  have hJe : H1.J e = e := by
    apply Qs_zero_unique hk _ (fun v => ?_) hw
    · rw [H1.J_f e le_rfl, e0, map_one]
    · rw [Qs_J]
      have : H1.J (v:H1) ∈ H10 := by
        rw [mem_H10, H1.J_f _ le_rfl, show H1.f (v:H1) 0 = 0 from v.2, map_zero]
      rw [hw ⟨_, this⟩, map_zero]
  obtain ⟨e1, r1, r2⟩ := regularity (u := e) (g := mulL V (H1.toL2 e) - (k:ℂ) ^ 2 • H1.toL2 e)
    (fun v => by
      have := hw v
      simp only [Q, ipk] at this
      rw [inner_sub_right, inner_smul_right]
      linear_combination this)
  have hre : ∀ x, 0 ≤ x → (H1.f e x).im = 0 := fun x hx => by
    have := H1.J_f e hx
    rw [hJe] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  refine ⟨e, e1, e0, r1, by rw [r2, neg_sub], hre, ?_⟩
  -- the derivative of a real function is real
  have hJ1 : H1.J e1 = e1 := by
    apply H1.toL2_injective
    apply Lp.ext
    have a1 : (H1.d (H1.J e) : ℝ → ℂ) =ᵐ[μp] fun x => conj (H1.d e x) := H1.J_d e
    rw [hJe] at a1
    filter_upwards [H1.ae_eq (H1.J e1), H1.ae_eq e1, a1, ae_μp_pos] with x b1 b2 b3 b4
    rw [b1, H1.J_f e1 b4.le, ← b2, r1]; exact b3.symm
  intro x hx
  have := H1.J_f e1 hx
  rw [hJ1] at this
  exact Complex.conj_eq_iff_im.1 this.symm

open Classical in
/-- the outer solution `e_k` -/
def outerFlux (k : ℝ) : H1 := if h : 0 < k then (exists_outer h).choose else 0
open Classical in
/-- its derivative -/
def outerSlope (k : ℝ) : H1 := if h : 0 < k then (exists_outer h).choose_spec.choose else 0

theorem outer_spec {k : ℝ} (hk : 0 < k) : OuterSol k (outerFlux k) (outerSlope k) := by
  unfold outerFlux outerSlope; rw [dif_pos hk, dif_pos hk]
  exact (exists_outer hk).choose_spec.choose_spec

/-- `D(k) = e_k'(0)` -/
def slopeD (k : ℝ) : ℝ := (H1.f (outerSlope k) 0).re

theorem outerSlope_trace {k : ℝ} (hk : 0 < k) : H1.f (outerSlope k) 0 = (slopeD k : ℂ) := by
  apply Complex.ext
  · simp [slopeD]
  · simp [(outer_spec hk).re1 0 le_rfl]

/-- `Q(e_k, χ) = -D(k) χ̄(0)` for all `χ ∈ H¹`. -/
theorem Qs_e {k : ℝ} (hk : 0 < k) (χ : H1) :
    Q k (outerFlux k) χ = -(slopeD k : ℂ) * conj (H1.f χ 0) := by
  have h := outer_spec hk
  have h1 := H1.ibp_inner (outerSlope k) χ
  rw [h.h1, h.h2, outerSlope_trace hk] at h1
  simp only [Q, ipk]
  simp only [inner_sub_right, inner_smul_right] at h1
  linear_combination h1

/-- uniqueness of `e_k` -/
theorem outer_unique {k : ℝ} (hk : 0 < k) {u : H1} (h0 : H1.f u 0 = 1)
    (h : ∀ v : H10, Q k u v = 0) : u = outerFlux k := by
  apply Qs_zero_unique hk _ h (fun v => ?_)
  · rw [h0, (outer_spec hk).e0]
  · rw [Qs_e hk, show H1.f (v:H1) 0 = 0 from v.2]; simp

/-- Trace splitting.
`Q(ψ) = -D(k) |ψ(0)|² + Q(ψ - ψ(0) e_k)`. -/
theorem Q_split {k : ℝ} (hk : 0 < k) (ψ : H1) :
    Qr k ψ = -slopeD k * ‖H1.f ψ 0‖ ^ 2 + Qr k (ψ - H1.f ψ 0 • outerFlux k) := by
  set p := H1.f ψ 0 with hp
  set χ := ψ - p • outerFlux k with hχ
  have h0 : H1.f χ 0 = 0 := by rw [hχ, H1.f_sub, H1.f_smul, (outer_spec hk).e0, ← hp]; ring
  have hψ : ψ = p • outerFlux k + χ := by rw [hχ]; abel
  have e1 : Q k (outerFlux k) χ = 0 := by rw [Qs_e hk, h0]; simp
  have e2 : Q k χ (outerFlux k) = 0 := by rw [← Qs_conj, e1, map_zero]
  have e3 : Q k (outerFlux k) (outerFlux k) = -(slopeD k : ℂ) := by rw [Qs_e hk, (outer_spec hk).e0]; simp
  have e4 : Q k ψ ψ = p * conj p * -(slopeD k : ℂ) + Q k χ χ := by
    nth_rewrite 1 2 [hψ]
    simp only [← inner_QOp, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    simp only [inner_QOp, e1, e2, e3]; ring
  rw [Qs_self, Qs_self, Complex.mul_conj, Complex.normSq_eq_norm_sq] at e4
  have : Qr k ψ = ‖p‖ ^ 2 * -slopeD k + Qr k χ := by exact_mod_cast e4
  rw [this]; ring

end Stagnation
