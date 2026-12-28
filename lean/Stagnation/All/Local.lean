import Stagnation.All.Interface
import Stagnation.Ground

/-! Local estimates at the neutral line. We use fixed averaging intervals
in ξ, eliminating the derivative of the weight along the transport. -/
open Set Filter Topology Tearing MeasureTheory
open Stagnation.Comoving
noncomputable section
namespace Stagnation.All

variable {s K l U : ℝ} {p : L2 →L[ℂ] ℂ}

theorem field_near (s : ℝ) {x : ℝ} (hx : 0 < x) :
    |F (r s * x)| ≤ β * x := by
  have h := mul_pos (r_pos s) hx
  rw [F,abs_mul,abs_of_pos β_pos,abs_of_pos (G_pos h)]
  exact mul_le_mul_of_nonneg_left ((G_small h.le).trans
    (mul_le_of_le_one_left hx.le (r_le s))) β_pos.le

theorem LocalAverage.field_bound (hp : LocalAverage l p)
    (s : ℝ) (hl : 0 < l) (g : H10) :
    ‖p (field s (H1.toL2 g))‖ ≤ β*l*(√l*‖H1.d g‖) := by
  apply hp.2
  filter_upwards [ae_μp_pos,field_value s (H1.toL2 g),H1.ae_eq g] with x hx e a
  intro h
  rw [e,a,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have bg := H1.f_sub_zero_le g hx.le
  rw [mem_H10.mp g.2,sub_zero] at bg
  exact mul_le_mul ((field_near s hx).trans (mul_le_mul_of_nonneg_left h β_pos.le))
    (bg.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (norm_nonneg _)))
    (norm_nonneg _) (mul_nonneg β_pos.le hl.le)

theorem LocalAverage.potential_bound (hp : LocalAverage l p)
    (s : ℝ) (a : H1) (ha : ∀ x ∈ Icc 0 l, ‖H1.f a x‖ ≤ U) :
    ‖p (mulL (scaled V (time s)) (H1.toL2 a))‖ ≤ 11*U := by
  apply hp.2
  filter_upwards [ae_μp_pos,mulL_ae (scaled_bdd bddV V_cont (time s)) (H1.toL2 a),
    H1.ae_eq a] with x hx e b
  intro h
  rw [e,b,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (V_le (mul_pos (r_pos s) hx).le) (ha x ⟨hx.le,h⟩)
    (norm_nonneg _) (by norm_num)

theorem coupling_le (hk : 0 < K) (s : ℝ) : coupling K s ≤ K := by
  have h := r_pos s
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ h.le (r_le s))).trans
    (mul_le_of_le_one_right hk.le (r_le s))

theorem avg : Avg := by
  have hβ := β_pos
  refine ⟨11+β,by positivity,?_⟩
  intro s K hk l hl p hp a g D U ha
  have hu := (norm_nonneg _).trans (ha 0 ⟨le_rfl,hl.le⟩)
  have hr := r_pos s
  have hc : 0 ≤ coupling K s := by unfold coupling; positivity
  rw [map_sub,map_sub,map_smul,map_smul]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hc,Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := mul_le_mul (coupling_le hk s) (hp.field_bound s hl g) (norm_nonneg _) hk.le
  have h2 := (p.le_opNorm D).trans (mul_le_mul_of_nonneg_right hp.1 (norm_nonneg _))
  have h3 := mul_le_mul (pow_le_one₀ hr.le (r_le s) (n := 2))
    (hp.potential_bound s a ha) (norm_nonneg _) one_pos.le
  rw [one_div,inv_mul_eq_div] at h2
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  linarith only [mul_nonneg hβ.le hu,show 0 ≤ K*l*√l*‖H1.d g‖ by positivity,
    show 0 ≤ (10+β)*(‖D‖ / √l) by positivity]

end Stagnation.All
