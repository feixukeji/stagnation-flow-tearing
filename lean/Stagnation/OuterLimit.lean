import Stagnation.OuterSolution
import Stagnation.Mixed

/-! The inverse-square tearing index. Subtract the solution at k = 1
and rescale the difference by k². This gives a bounded L² family.
Its zero-mean part converges weakly to zero. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {k : ℝ}

theorem Q_shift (k l : ℝ) (u v : H1) :
    Q k u v = Q l u v + ((k:ℂ)^2-(l:ℂ)^2)*⟪H1.toL2 v,H1.toL2 u⟫ := by
  unfold Q ipk; ring

theorem slope_diff (hk : 0 < k) :
    (slopeD k : ℂ) = slopeD 1 +
      (1-(k:ℂ)^2)*⟪H1.toL2 (outerFlux 1),H1.toL2 (outerFlux k)⟫ := by
  have e := Q_shift k 1 (outerFlux k) (outerFlux 1)
  rw [Qs_e hk,← Qs_conj 1,Qs_e one_pos,(outer_spec hk).e0,(outer_spec one_pos).e0] at e
  simp only [map_one,mul_one,map_neg,Complex.conj_ofReal,Complex.ofReal_one,one_pow] at e
  linear_combination -e

theorem outer_mass (hk : 0 < k) :
    (k:ℂ)^2*⟪H1.toL2 profile,H1.toL2 (outerFlux k)⟫ = 1 := by
  have e := Q_profile k (outerFlux k)
  rw [← Qs_conj k,Qs_e hk,profile_trace,(outer_spec hk).e0] at e
  have t := congrArg (starRingEnd ℂ) e
  simp only [map_zero,map_one,mul_zero,map_neg,Complex.conj_ofReal,map_mul,map_add,map_pow,
    inner_conj_symm] at t
  linear_combination -t

def rescaled (k : ℝ) : H1 := (k:ℂ)^2 • (outerFlux k - outerFlux 1)

theorem rescaled_trace (hk : 0 < k) : rescaled k ∈ H10 := by
  rw [mem_H10,rescaled,H1.f_smul,H1.f_sub,(outer_spec hk).e0,(outer_spec one_pos).e0]; ring

theorem rescaled_energy (hk : 0 < k) :
    (Qr k (rescaled k) : ℂ) = (k:ℂ)^2 * (1-(k:ℂ)^2) *
      ⟪H1.toL2 (rescaled k),H1.toL2 (outerFlux 1)⟫ := by
  rw [← Qs_self,← inner_QOp]
  nth_rw 2 [rescaled]
  rw [map_smul,map_sub,inner_smul_right,inner_sub_right,inner_QOp,inner_QOp,
    Qs_e hk,Q_shift k 1, Qs_e one_pos,mem_H10.mp (rescaled_trace hk)]
  simp only [map_zero,mul_zero,Complex.ofReal_one]; ring

theorem rescaled_mass (hk : 0 < k) :
    ⟪H1.toL2 profile,H1.toL2 (rescaled k)⟫ = 1 - (k:ℂ)^2 := by
  have a := outer_mass one_pos
  simp only [Complex.ofReal_one,one_pow,one_mul] at a
  rw [rescaled,map_smul,map_sub,inner_smul_right,inner_sub_right,mul_sub,
    outer_mass hk,a,mul_one]

def refNorm := ‖H1.toL2 (outerFlux 1)‖

theorem rescaled_bounds (hk : 0 < k) (hk1 : k ≤ 1) :
    ‖H1.toL2 (rescaled k)‖ ≤ refNorm ∧
    Qr 0 (rescaled k) ≤ k^2 * refNorm^2 := by
  have ge : k^2 * ‖H1.toL2 (rescaled k)‖^2 ≤ Qr k (rescaled k) :=
    Qr_ge k ⟨_,rescaled_trace hk⟩
  have h0 : 0 ≤ Qr k (rescaled k) := le_trans (by positivity) ge
  have a : Qr k (rescaled k) ≤ k^2 * (‖H1.toL2 (rescaled k)‖*refNorm) := by
    have e := congrArg norm (rescaled_energy hk)
    have s : 0 ≤ 1-k^2 := by nlinarith
    rw [Complex.norm_real,Real.norm_of_nonneg h0,norm_mul,norm_mul,← Complex.ofReal_pow,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg s] at e
    rw [e,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (sq_nonneg _))).trans
        (norm_inner_le_norm _ _)) (sq_nonneg _)
  have m := le_of_mul_le_mul_left (ge.trans a) (sq_pos_of_pos hk)
  have b : ‖H1.toL2 (rescaled k)‖ ≤ refNorm := by
    by_contra! z
    have p := (show 0 ≤ refNorm from norm_nonneg _).trans_lt z
    nlinarith
  refine ⟨b,?_⟩
  have c := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right b (show 0 ≤ refNorm from norm_nonneg _)) (sq_nonneg k)
  have d : Qr k (rescaled k) = Qr 0 (rescaled k) + k^2*‖H1.toL2 (rescaled k)‖^2 := by
    unfold Qr nk2; ring
  linarith [show 0 ≤ k^2*‖H1.toL2 (rescaled k)‖^2 by positivity]

def remnant (w : Mean) (k : ℝ) : H1 :=
  rescaled k - w.A (rescaled k) • profile

theorem remnant_zero (w : Mean) (g : L2) :
    Tendsto (fun k => ⟪g,H1.toL2 (remnant w k)⟫) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D,hD,h⟩ := derivative_coercive w
  obtain ⟨B,hB,b⟩ := w.bound
  have p := one_pos.trans_le hD
  have p' := one_pos.trans_le hB
  have n : 0 ≤ refNorm := norm_nonneg _
  have z : ∀ k > 0, remnant w k ∈ H10 := by
    intro k hk
    rw [mem_H10,remnant,H1.f_sub,H1.f_smul,profile_trace,mem_H10.mp (rescaled_trace hk)]; ring
  refine weak_zero (C := 1+refNorm+B*refNorm*‖H1.toL2 profile‖) (by positivity) ?_ ?_ g
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with k hk
    have j := (rescaled_bounds hk.1 hk.2.le).1
    refine ⟨z k hk.1,?_⟩
    rw [remnant,map_sub,map_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have e := (w.mass_bound b (rescaled k)).trans (mul_le_mul_of_nonneg_left j p'.le)
    exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  · have t : Tendsto (fun k : ℝ => √(D*(k^2*refNorm^2))) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous (fun k : ℝ => √(D*(k^2*refNorm^2))) := by fun_prop
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
    filter_upwards [Ioo_mem_nhdsGT one_pos] with k hk
    have e : w.A (remnant w k) = 0 := by rw [remnant,w.map_sub,w.map_smul,w.profile_A]; ring
    have u : Qr 0 (remnant w k) = Qr 0 (rescaled k) := by
      rw [remnant,sub_eq_add_neg,← neg_smul]
      exact Q_trace_cancel _ (mem_H10.mp (rescaled_trace hk.1)) _
    apply Real.le_sqrt_of_sq_le
    exact (h ⟨_,z k hk.1⟩ e).trans
      (mul_le_mul_of_nonneg_left (u.le.trans (rescaled_bounds hk.1 hk.2.le).2) p.le)

end Stagnation
