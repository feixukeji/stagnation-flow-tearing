import Stagnation.Grow.Force

/-! Decomposition of the error between the material equation and the
fixed generator. The large magnetic contribution has zero trace. -/
open Tearing Set
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {d k t S K P : ℝ}

theorem initial_field (hd : β*K = 1/d^3) (g : H10) :
    fieldMap d g = (K:ℂ) • (Bop 0 g:H1) := by
  apply H1.toL2_injective
  rw [fieldMap_val,map_smul,Bop_val,← hd,field,smul_apply,smul_smul,
    show scaled G (time 0) = G by funext x; simp [scaled,time]]
  push_cast
  rw [mul_comm]

theorem initial_response (hk : 0 < k) (e : k = All.sheet S K) (hd : β*K = 1/d^3)
    (a : Wave.Even) : drive k d a = (-K:ℂ) • response S K 0 a := by
  apply (LapOp0_bij hk).1
  apply ext_inner_left ℂ
  intro g
  rw [inner_LapOp0,inner_LapOp0,drive_eq hk,initial_field hd,Submodule.coe_smul_of_tower,
    ipk_smul_left,response_test hk e,r0,Lor_at_zero e,← inner_QOp,← inner_QOp,inner_smul_left,
    Complex.conj_ofReal]
  simp

def adjust (S K t : ℝ) (g : H10) :=
  inverse H10 (c S K t) (((4*r t^2*c S K t:ℝ):ℂ) • mass H10 g)

theorem adjust_bound (hk : 0 < k) (e : k = All.sheet S K) (ht : t ∈ Icc (0:ℝ) (1/8))
    (g : H10) : n k (adjust S K t g) ≤ 8*n k g := by
  let u := adjust S K t g
  have h : 0 < c S K t := by rw [c_scale e]; have := r_pos t; positivity
  have y : elliptic H10 (c S K t) u = ((4*r t^2*c S K t:ℝ):ℂ) • mass H10 g :=
    inverse_eq H10 h _
  have l := elliptic_form H10 (c S K t) u u
  rw [y,inner_smul_right,mass_form] at l
  have m := congrArg Complex.re l
  rw [Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,re_self,re_self] at m
  change _ = ‖H1.d u‖^2 + c S K t*‖H1.toL2 u‖^2 at m
  have b : k^2/2 ≤ c S K t := by
    rw [c_scale e]
    linarith only [mul_le_mul_of_nonneg_left (small_r ht) (sq_nonneg k)]
  have s : r t^2*c S K t ≤ k^2 := by
    refine (mul_le_of_le_one_left h.le (pow_le_one₀ (r_pos _).le (r_le _))).trans ?_
    rw [c_scale e]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (r_pos _).le (r_le _))
  have f : n k u ^ 2 ≤ 8*(n k u*n k g) := by
    rw [n_sq,nk2]
    have a := mul_le_mul_of_nonneg_left (Complex.re_le_norm ⟪H1.toL2 u,H1.toL2 g⟫)
      (by positivity : 0 ≤ 4*r t^2*c S K t)
    change 4*r t^2*c S K t*(⟪H1.toL2 u,H1.toL2 g⟫).re = _ at m
    linarith only [a,m,mass_pair hk g u,sq_nonneg ‖H1.d u‖,
      mul_le_mul_of_nonneg_right b (sq_nonneg ‖H1.toL2 u‖),
      mul_le_mul_of_nonneg_right s (norm_nonneg ⟪H1.toL2 u,H1.toL2 g⟫)]
  change n k u ≤ _
  nlinarith [n_nn k u,n_nn k g]

def indChange (K t : ℝ) (g : H10) : H1 :=
  (K:ℂ) • (((r t^3:ℝ):ℂ) • (Bop t g:H1) - Bop 0 g)
def velChange (S K t : ℝ) (a : Wave.Even) : H10 :=
  (-K:ℂ) • (response S K t a-response S K 0 a) +
  (K:ℂ) • (((1-r t^3:ℝ):ℂ) • response S K t a)

theorem ind_trace (K t : ℝ) (g : H10) : p (indChange K t g) = 0 := by
  simp [indChange,Bop_trace]

theorem ind_bound (hk : 0 < k) (hK : 0 < K) (ht : 0 ≤ t) (g : H10) :
    n k (indChange K t g) ≤ 210000*(β*K)*t*n k g := by
  rw [indChange,n_smul,Complex.norm_real,Real.norm_of_nonneg hK.le]
  linarith only [mul_le_mul_of_nonneg_left (weighted_induction hk ht g) hK.le]

theorem vel_bound (hk : 0 < k) (hK : 0 < K) (e : k = All.sheet S K)
    (ht : t ∈ Icc (0:ℝ) (1/8)) (a : Wave.Even) :
    n k (velChange S K t a) ≤ 110000*(β*K)*t*nA k a := by
  have bp := β_pos
  have t0 := ht.1
  have p := nA_nn k a
  rw [velChange,Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,Submodule.coe_sub,neg_smul,neg_add_eq_sub]
  refine (n_sub hk _ _).trans ?_
  rw [n_smul,n_smul,n_smul]
  simp only [Complex.norm_real,Real.norm_of_nonneg hK.le,Real.norm_eq_abs,abs_of_pos hK,
    abs_sub_comm (1:ℝ)]
  have z := rpow_change t0 3
  norm_num at z
  linarith only [mul_le_mul_of_nonneg_left (response_change hk e ht a) hK.le,
    mul_le_mul_of_nonneg_left (mul_le_mul z (response_bound hk e ht a)
      (n_nn _ _) (by positivity)) hK.le,show 0 ≤ β*K*t*nA k a by positivity]

def shiftA (k S K t : ℝ) (a : H1) :=
  ((k^2-c S K t:ℝ):ℂ) • a - mulH V_smooth a
def shiftG (P k S K t : ℝ) (g : H10) :=
  ((P*(k^2-c S K t)-2*r t^2:ℝ):ℂ) • g + adjust S K t g

set_option maxHeartbeats 900000 in
theorem res_eq (hk : 0 < k) (e : k = All.sheet S K) (hd : β*K = 1/d^3)
    (P t : ℝ) (u : Block) :
    vec (residualOp P S K k d t u) =
    HH.mk (shiftA k S K t u.1) (shiftG P k S K t u.2) +
    HH.mk (indChange K t u.2) (velChange S K t u.1) := by
  have a : (aPart Wave.Even H10 S K t u : H1) =
      ((1-c S K t:ℝ):ℂ) • (u.1:H1) + ((r t^2*(K*r t):ℝ):ℂ) • (Bop t u.2:H1) := rfl
  have g : gPart Wave.Even H10 P S K t u =
      ((P*(1-c S K t)-2*r t^2:ℝ):ℂ) • u.2 + (adjust S K t u.2 -
        ((r t^2*(K*r t):ℝ):ℂ) • response S K t u.1) := by
    change ((P*(1-c S K t)-2*r t^2:ℝ):ℂ) • u.2 + inverse H10 (c S K t)
      (((4*r t^2*c S K t:ℝ):ℂ) • mass H10 u.2 -
        ((r t^2*(K*r t):ℝ):ℂ) • Lor S K t u.1) = _
    rw [map_sub,map_smul (inverse H10 _) _ (Lor S K t u.1)]; rfl
  apply HH.ext'
  · change (aPart Wave.Even H10 S K t u : H1) - freeA k d (vec u) =
      shiftA k S K t u.1 + indChange K t u.2
    rw [a,freeA_eq,initial_field hd,shiftA,indChange]
    simp only [vec,HH.p1_mk,HH.p2_mk]
    push_cast; module
  suffices h : gPart Wave.Even H10 P S K t u - freeG P k d (vec u) =
      shiftG P k S K t u.2 + velChange S K t u.1 from congrArg Subtype.val h
  rw [g,freeG_eq,vec,HH.p1_mk,HH.p2_mk,initial_response hk e hd,shiftG,velChange]
  push_cast; module

end Stagnation.Grow
