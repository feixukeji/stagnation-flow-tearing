import Stagnation.Grow.Budget
import Stagnation.Grow.Residual

/-! Perturbation bound for the actual solution on a frozen interval.
Uniform in the sheet wavenumber, even for κ much smaller than d. -/
open Set Filter Topology Tearing Stagnation.Comoving
noncomputable section
namespace Stagnation.Grow
variable {P k S K d t : ℝ}

theorem shiftA_bound (hk : k ∈ Ioc (0:ℝ) 1) (e : k = All.sheet S K) (t : ℝ) (a : H1) :
    n k (shiftA k S K t a) ≤ 53000*nA k a ∧ ‖p (shiftA k S K t a)‖ ≤ 3*‖p a‖ := by
  have v : |k^2-c S K t| ≤ 1 := by
    rw [c_scale e,abs_le]
    have l := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ (r_pos t).le (r_le _) (n := 4))
    constructor <;> linarith [pow_le_one₀ hk.1.le hk.2 (n := 2),sq_nonneg k,
      show 0 ≤ k^2*r t^4 by positivity]
  constructor
  · refine (n_sub hk.1 _ _).trans ?_
    rw [n_smul,Complex.norm_real,Real.norm_eq_abs]
    linarith only [n_V hk.1 a,(nA_bounds k a).1,nA_nn k a,
      mul_le_mul_of_nonneg_right v (n_nn k a)]
  rw [shiftA,map_sub,map_smul,smul_eq_mul,p_apply (mulH V_smooth a),mulH_f V_smooth _ le_rfl]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    show V 0 = 2 by simp [V],abs_of_pos (by norm_num : (0:ℝ) < 2),p_apply]
  linarith only [mul_le_mul_of_nonneg_right v (norm_nonneg (H1.f a 0))]

theorem shiftG_bound (hp : 0 ≤ P) (hk : k ∈ Ioc (0:ℝ) 1) (e : k = All.sheet S K)
    (ht : t ∈ Icc (0:ℝ) (1/8)) (u : H10) :
    n k (shiftG P k S K t u) ≤ (2*P+20)*n k u := by
  have b : |P*(k^2-c S K t)-2*r t^2| ≤ P+2 := by
    rw [c_scale e,abs_le]
    have a := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ (r_pos t).le (r_le _) (n := 4))
    have c := mul_nonneg hp (sub_nonneg.mpr a)
    have d := mul_le_of_le_one_right hp (pow_le_one₀ hk.1.le hk.2 (n := 2))
    constructor <;> linarith [sq_nonneg (r t),pow_le_one₀ (r_pos t).le (r_le t) (n := 2),
      show 0 ≤ P*k^2*r t^4 by positivity]
  rw [shiftG,Submodule.coe_add,Submodule.coe_smul_of_tower,← sub_neg_eq_add]
  refine (n_sub hk.1 _ _).trans ?_
  have a (x : H1) : n k (-x) = n k x := by simp [n,nk2]
  rw [a,n_smul,Complex.norm_real,Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right b (n_nn k u),adjust_bound hk.1 e ht u]

def price (P : ℝ) := 50000000000 + (2*P+20)^2
theorem price_pos (P : ℝ) : 0 < price P := by unfold price; positivity

theorem shift_budget (hp : 0 ≤ P) (hk : k ∈ Ioc (0:ℝ) 1) (e : k = All.sheet S K)
    (ht : t ∈ Icc (0:ℝ) (1/8)) (hd : d ∈ Ioc (0:ℝ) 1) (u : Block) :
    budget k d (HH.mk (shiftA k S K t u.1) (shiftG P k S K t u.2)) ≤
      price P * budget k d (vec u) := by
  have dp := hd.1
  obtain ⟨a,b⟩ := shiftA_bound hk e t u.1
  have l := pow_le_pow_left₀ (n_nn _ _) a 2
  have j := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) b 2) dp.le
  have z := pow_le_pow_left₀ (n_nn _ _) (shiftG_bound hp hk e ht u.2) 2
  have m := nA_budget hd k (vec u)
  obtain ⟨-,n,q,-⟩ := budget_parts hd k (vec u)
  have v := budget_nn dp k (vec u)
  rw [mul_pow] at l z j
  rw [show (3:ℝ)^2*‖p (u.1:H1)‖^2/d = 9*(‖p (u.1:H1)‖^2/d) by ring] at j
  change nA k u.1 ^ 2 ≤ _ at m
  change Grow.n k u.2 ^ 2 ≤ _ at n
  change ‖p u.1‖^2/d ≤ _ at q
  rw [budget,phys,HH.p1_mk,HH.x_mk,← n_sq,← n_sq,price]
  linarith only [l,j,z,m,q,v,mul_le_mul_of_nonneg_left n (sq_nonneg (2*P+20))]

theorem change_budget (hk : 0 < k) (hK : 0 < K) (e : k = All.sheet S K)
    (ht : t ∈ Icc (0:ℝ) (1/8)) (hd : d ∈ Ioc (0:ℝ) 1) (u : Block) :
    budget k d (HH.mk (indChange K t u.2) (velChange S K t u.1)) ≤
      300000000000*(β*K*t)^2 * budget k d (vec u) := by
  have v := budget_nn hd.1 k (vec u)
  have a := pow_le_pow_left₀ (n_nn _ _) (ind_bound hk hK ht.1 u.2) 2
  have b := pow_le_pow_left₀ (n_nn _ _) (vel_bound hk hK e ht u.1) 2
  have m := nA_budget hd k (vec u)
  have n := (budget_parts hd k (vec u)).2.1
  change nA k u.1 ^ 2 ≤ _ at m
  change Grow.n k u.2 ^ 2 ≤ _ at n
  rw [budget,phys,HH.p1_mk,HH.x_mk,ind_trace,norm_zero,← n_sq,← n_sq]
  norm_num
  linarith only [a,b,mul_le_mul_of_nonneg_left m (sq_nonneg (β*K*t)),
    mul_le_mul_of_nonneg_left n (sq_nonneg (β*K*t)),mul_nonneg (sq_nonneg (β*K*t)) v]

theorem residual_bound (hp : 0 ≤ P) :
    ∃ C > 0, ∀ {d k S K t : ℝ}, d ∈ Ioc (0:ℝ) 1 → k ∈ Ioc (0:ℝ) 1 →
    0 < K → k = All.sheet S K → β*K = 1/d^3 → t ∈ Icc (0:ℝ) (1/8) → ∀ u : Block,
    d * N k d (vec (residualOp P S K k d t u)) ≤
      C*(1+(β*K*t)^2)*N k d (vec u) := by
  obtain ⟨B,hB,f⟩ := budget_compare
  have bp := one_pos.trans_le hB
  have p := price_pos P
  refine ⟨2*B^2*(price P + 300000000000),by positivity,?_⟩
  intro d k S K t hd hk hK e a ht u
  let x := HH.mk (shiftA k S K t u.1) (shiftG P k S K t u.2)
  let z := HH.mk (indChange K t u.2) (velChange S K t u.1)
  have dp := hd.1
  have y := N_nn k dp (vec u)
  have g := (f d hd k (vec u)).1
  have h := (f d hd k x).2.trans (mul_le_mul_of_nonneg_left (shift_budget hp hk e ht hd u) bp.le)
  have j := (f d hd k z).2.trans (mul_le_mul_of_nonneg_left (change_budget hk.1 hK e ht hd u) bp.le)
  rw [res_eq hk.1 e a]
  refine (mul_le_mul_of_nonneg_left (N_add k dp x z) dp.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h j) dp.le,
    mul_le_mul_of_nonneg_left g (show 0 ≤ B*(price P+300000000000*(β*K*t)^2) by positivity),
    show 0 ≤ B^2*(300000000000+price P*(β*K*t)^2)*N k d (vec u) by positivity]

theorem residual_small (hp : 0 ≤ P) {L ε : ℝ} (hl : 0 < L) (he : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ {k S K : ℝ}, k ∈ Ioc (0:ℝ) 1 →
    0 < K → k = All.sheet S K → β*K = 1/d^3 → ∀ t ∈ Icc 0 (L*d^2), ∀ u : Block,
      N k d (vec (residualOp P S K k d t u)) ≤ (ε/d^2)^2*N k d (vec u) := by
  obtain ⟨C,hC,b⟩ := residual_bound hp
  have a : Continuous (fun d : ℝ => C*(d^3 + L^2*d)) := by fun_prop
  have z : Continuous (fun d : ℝ => L*d^2) := by fun_prop
  filter_upwards [Ioc_mem_nhdsGT one_pos,
    mem_nhdsWithin_of_mem_nhds (a.continuousAt.eventually (gt_mem_nhds
      (show C*((0:ℝ)^3+L^2*0) < ε^2 by simpa using sq_pos_of_pos he))),
    mem_nhdsWithin_of_mem_nhds (z.continuousAt.eventually (gt_mem_nhds
      (show L*(0:ℝ)^2 < 1/8 by norm_num)))] with d hd h s
  intro k S K hk hK e f t ht u
  have dp := hd.1
  have q : C*(1+(β*K*t)^2) ≤ d*(ε/d^2)^2 := by
    rw [f]
    have z := pow_le_pow_left₀ ht.1 ht.2 2
    field_simp
    linarith only [mul_le_mul_of_nonneg_left z hC.le,
      mul_le_mul_of_nonneg_left h.le (pow_nonneg dp.le 3)]
  apply le_of_mul_le_mul_left _ dp
  rw [← mul_assoc d ((ε/d^2)^2)]
  exact (b hd hk hK e f ⟨ht.1,ht.2.trans s.le⟩ u).trans
    (mul_le_mul_of_nonneg_right q (N_nn _ dp _))

end Stagnation.Grow
