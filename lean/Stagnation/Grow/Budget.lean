import Stagnation.Grow.Coupling

/-! An intermediate norm for the forcing terms. Losing d^(-1/2) in
norm on the bounded part of the generator is harmless on intervals
of length O(d²). -/
open Tearing Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Grow
variable {d k : ℝ}

def budget (k d : ℝ) (U : HH) := phys k U + ‖p (HH.p1 U)‖^2/d

theorem budget_nn (hd : 0 < d) (k : ℝ) (U : HH) : 0 ≤ budget k d U :=
  add_nonneg (phys_nn _ _) (by positivity)

theorem budget_parts (hd : d ∈ Ioc (0:ℝ) 1) (k : ℝ) (U : HH) :
    n k (HH.p1 U)^2 ≤ budget k d U ∧ n k (HH.x U)^2 ≤ budget k d U ∧
    ‖p (HH.p1 U)‖^2/d ≤ budget k d U ∧ ‖p (HH.p1 U)‖^2 ≤ budget k d U := by
  have dp := hd.1
  have p : ‖p (HH.p1 U)‖^2/d ≤ budget k d U := le_add_of_nonneg_left (phys_nn _ _)
  have q : phys k U ≤ budget k d U := le_add_of_nonneg_right (by positivity)
  rw [n_sq,n_sq]
  exact ⟨(le_add_of_nonneg_right (nk2_nonneg _ _)).trans q,
    (le_add_of_nonneg_left (nk2_nonneg _ _)).trans q,p,
    ((le_div_iff₀ dp).mpr (mul_le_of_le_one_right (sq_nonneg _) hd.2)).trans p⟩

theorem weight_budget (hd : d ∈ Ioc (0:ℝ) 1) (k : ℝ) (U : HH) :
    ‖All.weight (H1.toL2 (HH.p1 U))‖^2 ≤ 6*budget k d U := by
  obtain ⟨a,-,-,t⟩ := budget_parts hd k U
  rw [p_apply] at t
  linarith only [a,t,All.hardy (HH.p1 U),pow_le_pow_left₀ (norm_nonneg _) (nd k (HH.p1 U)) 2]

theorem nA_budget (hd : d ∈ Ioc (0:ℝ) 1) (k : ℝ) (U : HH) :
    nA k (HH.p1 U)^2 ≤ 14*budget k d U := by
  unfold nA
  linarith only [weight_budget hd k U,(budget_parts hd k U).1,
    sq_nonneg (n k (HH.p1 U)-‖All.weight (H1.toL2 (HH.p1 U))‖)]

theorem budget_compare : ∃ B ≥ 1, ∀ d ∈ Ioc (0:ℝ) 1, ∀ k : ℝ, ∀ U : HH,
    d*budget k d U ≤ B*N k d U ∧ N k d U ≤ B*budget k d U := by
  obtain ⟨C,hC,f⟩ := phys_le_N
  obtain ⟨D,hD,g⟩ := A_all
  let B := C+156004+4*D
  refine ⟨B,by unfold B; linarith,fun d hd k U => ?_⟩
  have dp := hd.1
  have u := N_nn k dp U
  have v := budget_nn dp k U
  constructor
  · have t : ‖p (HH.p1 U)‖^2/d ≤ N k d U := by
      rw [N_eq k dp]
      linarith [rest_nn (HH.p1 U),nk2_nonneg k (HH.x U),
        show 0 ≤ k^2*‖H1.toL2 (HH.p1 U)‖^2 + d*‖A (HH.p1 U)‖^2 by positivity]
    unfold budget B
    linarith only [f k d hd U,t,mul_le_mul_of_nonneg_right hD u,u,
      mul_le_of_le_one_left (by positivity : 0 ≤ ‖p (HH.p1 U)‖^2/d) hd.2]
  let a := HH.p1 U
  obtain ⟨m,-,q,t⟩ := budget_parts hd k U
  have w := All.weighted_pair (H1.toL2 a) (fun _ h => All.q_weight 0 h) (All.pot_ae 0 _)
  rw [← All.mul_q,show All.q 0 = V by funext x; simp [All.q,r0],inner_V_self,
    Complex.ofReal_re] at w
  have z : E k U ≤ 156001*budget k d U := by
    rw [show E k U = phys k U - Vq a by unfold E phys Qr a; ring]
    have j : phys k U ≤ budget k d U := le_add_of_nonneg_right (by positivity)
    unfold a at w ⊢
    linarith only [j,(abs_le.mp w).1,weight_budget hd k U]
  have r : ‖A a‖^2 ≤ 2*D*budget k d U := by
    have e := (pow_le_pow_left₀ (norm_nonneg _) (nd k a) 2).trans m
    refine (g a).trans ?_
    rw [mul_assoc,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by unfold a at *; linarith only [e,t]) (by linarith)
  have b : ‖coord d U‖^2/d ≤ 2*budget k d U + 4*D*budget k d U := by
    have l := norm_add_le (p a) ((d:ℂ)*A a)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg dp.le] at l
    have y : ‖coord d U‖^2 ≤ 2*(‖p a‖^2 + d^2*‖A a‖^2) := by
      change ‖p a+(d:ℂ)*A a‖^2 ≤ _
      linarith only [pow_le_pow_left₀ (norm_nonneg _) l 2,sq_nonneg (‖p a‖-d*‖A a‖)]
    have e := (mul_le_of_le_one_left (sq_nonneg _) hd.2).trans r
    rw [div_le_iff₀ dp] at q
    rw [div_le_iff₀ dp]
    unfold a at *
    linarith only [y,q,mul_le_mul_of_nonneg_left e dp.le]
  unfold B
  rw [N]
  linarith only [z,b,v,mul_le_mul_of_nonneg_right hC v]

theorem Vx_weight (u : L2) :
    ‖mulL All.Vx u‖ ≤ 26000*‖All.weight u‖ := by
  apply L2.norm_le_of_ae (by norm_num)
  unfold All.weight
  filter_upwards [mulL_ae V_smooth.bm' u,mulL_ae All.wC1.bm u,ae_μp_pos] with x a b hx
  rw [a,b,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (All.w_pos _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [All.w,abs_of_pos hx,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h : x*|All.Vx x| ≤ 13000 := by
    rw [All.Vx,abs_div,abs_of_pos hx,mul_div_cancel₀ _ hx.ne']
    exact All.z_bound hx
  linarith [All.Vx_bound hx]

theorem n_V (hk : 0 < k) (a : H1) : n k (mulH V_smooth a) ≤ 26022*nA k a := by
  have h (u : L2) : ‖mulL V u‖ ≤ 11*‖u‖ :=
    mulL_norm_le bddV (by norm_num) (fun _ hx => V_le hx.le) _
  refine (n_le hk _).trans ?_
  rw [mulH_dL2,mulH_toL2]
  unfold nA
  linarith only [(norm_add_le _ _).trans (add_le_add (Vx_weight (H1.toL2 a)) (h (H1.d a))),
    mul_le_mul_of_nonneg_left (h (H1.toL2 a)) hk.le,nv k a,nd k a,n_nn k a,
    norm_nonneg (All.weight (H1.toL2 a))]

end Stagnation.Grow
