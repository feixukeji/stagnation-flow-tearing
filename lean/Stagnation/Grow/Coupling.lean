import Stagnation.Grow.Variation
import Stagnation.Grow.Material

/-! Norm bounds for the two off-diagonal terms. The velocity input is
Dirichlet; the flux input is measured with its trace. -/
open Tearing Set Filter Topology
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {k t S K : ℝ}

def n (k : ℝ) (u : H1) := √(nk2 k u)
def nA (k : ℝ) (u : H1) := n k u + ‖All.weight (H1.toL2 u)‖

theorem n_nn (k : ℝ) (u : H1) : 0 ≤ n k u := Real.sqrt_nonneg _
theorem n_sq (k : ℝ) (u : H1) : n k u ^ 2 = nk2 k u := Real.sq_sqrt (nk2_nonneg _ _)
theorem nA_nn (k : ℝ) (u : H1) : 0 ≤ nA k u := add_nonneg (n_nn _ _) (norm_nonneg _)

theorem nd (k : ℝ) (u : H1) : ‖H1.d u‖ ≤ n k u :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
theorem nv (k : ℝ) (u : H1) : k*‖H1.toL2 u‖ ≤ n k u := by
  apply Real.le_sqrt_of_sq_le; rw [mul_pow]; exact le_add_of_nonneg_left (sq_nonneg _)
theorem n_le (hk : 0 < k) (u : H1) : n k u ≤ ‖H1.d u‖ + k*‖H1.toL2 u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [n_sq,nk2]; linarith [show 0 ≤ k*‖H1.d u‖*‖H1.toL2 u‖ by positivity]
theorem n_smul (k : ℝ) (a : ℂ) (u : H1) : n k (a • u) = ‖a‖*n k u := by
  unfold n nk2
  simp only [map_smul,norm_smul,mul_pow]
  rw [mul_left_comm (k^2),← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
theorem n_sub (hk : 0 < k) (u v : H1) : n k (u-v) ≤ 2*(n k u+n k v) := by
  refine (n_le hk _).trans ?_
  rw [map_sub,map_sub]
  linarith only [norm_sub_le (H1.d u) (H1.d v),nd k u,nd k v,nv k u,nv k v,
    mul_le_mul_of_nonneg_left (norm_sub_le (H1.toL2 u) (H1.toL2 v)) hk.le]

def Bop (t : ℝ) := flux Wave.Even H10 t
def Lor (S K t : ℝ) := force Wave.Even H10 S K t

theorem Bop_val (t : ℝ) (g : H10) : H1.toL2 (Bop t g) = field t (H1.toL2 g) := by
  rw [Bop,flux_eq le_top,mulH_toL2,B_field]
theorem Bop_dx (t : ℝ) (g : H10) : H1.d (Bop t g) =
    Comoving.slope t (H1.toL2 g) + field t (H1.d g) := by
  rw [Bop,flux_eq le_top,mulH_dL2,Comoving.B_slope,B_field]
theorem Bop_trace (t : ℝ) (g : H10) : p (Bop t g) = 0 := by
  rw [Bop,flux_eq le_top,p_apply,mulH_f _ _ le_rfl,mem_H10.mp g.2,mul_zero]

theorem induction_bound (hk : 0 < k) (t : ℝ) (g : H10) :
    n k (Bop t g) ≤ 28*β*n k g := by
  have bp := β_pos
  refine (n_le hk _).trans ?_
  rw [Bop_dx,Bop_val]
  have w : ‖All.weight (H1.toL2 g)‖ ≤ 2*n k g :=
    (All.hardy_zero g).trans (mul_le_mul_of_nonneg_left (nd k g) zero_le_two)
  have a := (norm_add_le _ _).trans (add_le_add (All.slope_weight t (H1.toL2 g))
    (field_bound t (H1.d g)))
  linarith only [a,mul_le_mul_of_nonneg_left w bp.le,mul_le_mul_of_nonneg_left (nd k g) bp.le,
    mul_le_mul_of_nonneg_left (field_bound t (H1.toL2 g)) hk.le,
    mul_le_mul_of_nonneg_left (nv k g) bp.le]

theorem induction_change (hk : 0 < k) (ht : 0 ≤ t) (g : H10) :
    n k ((Bop t g:H1)-Bop 0 g) ≤ 104144*β*t*n k g := by
  have bp := β_pos
  refine (n_le hk _).trans ?_
  rw [map_sub,map_sub,Bop_dx,Bop_dx,Bop_val,Bop_val,add_sub_add_comm]
  have w : ‖All.weight (H1.toL2 g)‖ ≤ 2*n k g :=
    (All.hardy_zero g).trans (mul_le_mul_of_nonneg_left (nd k g) zero_le_two)
  have a := (norm_add_le _ _).trans (add_le_add (slope_change ht (H1.toL2 g))
    (field_change ht (H1.d g)))
  have p := mul_nonneg bp.le ht
  linarith only [a,mul_le_mul_of_nonneg_left w p,mul_le_mul_of_nonneg_left (nd k g) p,
    mul_le_mul_of_nonneg_left (field_change ht (H1.toL2 g)) hk.le,
    mul_le_mul_of_nonneg_left (nv k g) p]

theorem weighted_induction (hk : 0 < k) (ht : 0 ≤ t) (g : H10) :
    n k (((r t^3:ℝ):ℂ) • (Bop t g:H1) - Bop 0 g) ≤ 210000*β*t*n k g := by
  have bp := β_pos
  rw [show ((r t^3:ℝ):ℂ) • (Bop t g:H1) - Bop 0 g =
    ((Bop t g:H1)-Bop 0 g) - ((1-r t^3:ℝ):ℂ) • (Bop t g:H1) by
      push_cast; rw [sub_smul,one_smul]; abel]
  refine (n_sub hk _ _).trans ?_
  rw [n_smul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  have e := rpow_change ht 3
  norm_num at e
  linarith only [induction_change hk ht g,
    mul_le_mul e (induction_bound hk t g) (n_nn _ _) (by positivity),
    mul_nonneg (mul_nonneg bp.le ht) (n_nn k g)]

theorem Lor_eq (S K t : ℝ) (a : Wave.Even) (g : H10) :
    ⟪g,Lor S K t a⟫ = ⟪H1.d g,field t (H1.d a) - Comoving.slope t (H1.toL2 a)⟫ +
      (c S K t:ℂ)*⟪H1.toL2 g,field t (H1.toL2 a)⟫ :=
  force_form _ _ S K t a g

theorem c_scale (e : k = All.sheet S K) (t : ℝ) :
    c S K t = k^2*r t^4 := by rw [All.c_sheet,e]; ring

theorem c0 (e : k = All.sheet S K) : c S K 0 = k^2 := by rw [c_scale e,r0]; ring

theorem Lor_at_zero (e : k = All.sheet S K) (a : Wave.Even) (g : H10) :
    ⟪g,Lor S K 0 a⟫ = Q k a (Bop 0 g) := by
  have p : All.pot 0 = mulL V := by
    rw [← All.mul_q,show All.q 0 = V by funext x; simp [All.q,r0]]
  have eq (b : Wave.Even) : (⟪g,Lor S K 0 b⟫).re = (Q k b (Bop 0 g)).re := by
    have z := All.cancel (X := Wave.Even) le_top (Or.inr (le_refl H10)) S K 0 b g
    rw [p,c0 e] at z
    rw [Q,ipk,Complex.sub_re,Complex.add_re,← Complex.ofReal_pow,Complex.re_ofReal_mul,
      All.re_swap (H1.toL2 (Bop 0 g))]
    rw [All.re_swap (H1.d (Bop 0 g)),All.re_swap (H1.toL2 (Bop 0 g))]
    change (⟪g,Lor S K 0 b⟫).re = form (k^2) b (Bop 0 g) -
      (⟪mulL V (val Wave.Even b),val Wave.Even (Bop 0 g)⟫).re
    unfold Lor Bop
    linarith only [z]
  apply Complex.ext (eq a)
  have t := eq (Complex.I • a)
  rw [map_smul,inner_smul_right,Submodule.coe_smul_of_tower,← inner_QOp,map_smul,
    inner_smul_right,inner_QOp,Complex.I_mul_re,Complex.I_mul_re] at t
  exact neg_injective t

end Stagnation.Grow
