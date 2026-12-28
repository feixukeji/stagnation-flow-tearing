import Stagnation.Grow.Coupling

open Tearing Set
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {k t S K : ℝ}

theorem mass_pair (hk : 0 < k) (u v : H1) :
    k^2 * ‖⟪H1.toL2 v,H1.toL2 u⟫‖ ≤ n k v * n k u := by
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul (nv k v) (nv k u) (by positivity) (n_nn _ _)]

theorem nA_bounds (k : ℝ) (u : H1) :
    n k u ≤ nA k u ∧ ‖All.weight (H1.toL2 u)‖ ≤ nA k u :=
  ⟨le_add_of_nonneg_right (norm_nonneg _),le_add_of_nonneg_left (n_nn _ _)⟩

theorem Lor_bound (hk : 0 < k) (e : k = All.sheet S K) (t : ℝ)
    (a : Wave.Even) (g : H10) :
    ‖⟪g,Lor S K t a⟫‖ ≤ 18*β*n k g*nA k a := by
  have bp := β_pos
  have p := n_nn k g
  obtain ⟨u,v⟩ := nA_bounds k a
  have f : ‖field t (H1.d a) - Comoving.slope t (H1.toL2 a)‖ ≤ 14*β*nA k a := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [field_bound t (H1.d a),All.slope_weight t (H1.toL2 a),
      mul_le_mul_of_nonneg_left ((nd k a).trans u) bp.le,mul_le_mul_of_nonneg_left v bp.le]
  have m : k*‖field t (H1.toL2 a)‖ ≤ 4*β*nA k a := by
    linarith only [mul_le_mul_of_nonneg_left (field_bound t (H1.toL2 a)) hk.le,
      mul_le_mul_of_nonneg_left ((nv k a).trans u) bp.le]
  rw [Lor_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,c_scale e,Real.norm_of_nonneg (by positivity)]
  have b := (norm_inner_le_norm (𝕜 := ℂ) (H1.d g) _).trans
    (mul_le_mul (nd k g) f (norm_nonneg _) p)
  have c := mul_le_mul_of_nonneg_left
    (norm_inner_le_norm (𝕜 := ℂ) (H1.toL2 g) (field t (H1.toL2 a))) (sq_nonneg k)
  have r := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ (r_pos t).le (r_le t) (n := 4))
  linarith only [b,c,mul_le_mul (nv k g) m (by positivity) p,
    mul_le_mul_of_nonneg_right r (norm_nonneg ⟪H1.toL2 g,field t (H1.toL2 a)⟫)]

theorem Lor_change (hk : 0 < k) (e : k = All.sheet S K) (ht : 0 ≤ t)
    (a : Wave.Even) (g : H10) :
    ‖⟪g,Lor S K t a⟫-⟪g,Lor S K 0 a⟫‖ ≤ 53000*β*t*n k g*nA k a := by
  have bp := β_pos
  have p := n_nn k g
  have q := nA_nn k a
  have bt := mul_nonneg bp.le ht
  obtain ⟨u,v⟩ := nA_bounds k a
  let D := fun s => field s (H1.d a) - Comoving.slope s (H1.toL2 a)
  let M := fun s => ⟪H1.toL2 g,field s (H1.toL2 a)⟫
  have f : ‖D t-D 0‖ ≤ 52072*β*t*nA k a := by
    unfold D; rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith only [field_change ht (H1.d a),slope_change ht (H1.toL2 a),
      mul_le_mul_of_nonneg_left ((nd k a).trans u) bt,mul_le_mul_of_nonneg_left v bt]
  have b := (norm_inner_le_norm (𝕜 := ℂ) (H1.d g) _).trans
    (mul_le_mul (nd k g) f (norm_nonneg _) p)
  have m : k^2 * ‖M t - M 0‖ ≤ 40*β*t*n k g*nA k a := by
    unfold M
    rw [← inner_sub_right]
    have w := (norm_inner_le_norm (𝕜 := ℂ) (H1.toL2 g) _).trans
      (mul_le_mul_of_nonneg_left (field_change ht (H1.toL2 a)) (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg k),
      mul_le_mul_of_nonneg_left (mul_le_mul (nv k g) ((nv k a).trans u) (by positivity) p) bt]
  have j : k^2*‖M t‖ ≤ 4*β*n k g*nA k a := by
    have w := (norm_inner_le_norm (𝕜 := ℂ) (H1.toL2 g) _).trans
      (mul_le_mul_of_nonneg_left (field_bound t (H1.toL2 a)) (norm_nonneg _))
    unfold M
    linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg k),
      mul_le_mul_of_nonneg_left (mul_le_mul (nv k g) ((nv k a).trans u) (by positivity) p) bp.le]
  have l := rpow_change ht 4
  norm_num at l
  have eq : ⟪g,Lor S K t a⟫-⟪g,Lor S K 0 a⟫ = ⟪H1.d g,D t-D 0⟫ +
      (k:ℂ)^2*(M t-M 0) + ((r t^4-1:ℝ):ℂ)*((k:ℂ)^2*M t) := by
    rw [inner_sub_right,Lor_eq,Lor_eq,c_scale e,c0 e]
    unfold M D; push_cast; ring
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.norm_real,Real.norm_eq_abs]
  linarith only [b,m,mul_le_mul l j (by positivity) (by positivity),
    show 0 ≤ β*t*n k g*nA k a by positivity]

def response (S K t : ℝ) (a : Wave.Even) :=
  inverse H10 (c S K t) (Lor S K t a)

theorem response_test (hk : 0 < k) (e : k = All.sheet S K)
    (t : ℝ) (a : Wave.Even) (g : H10) :
    ipk k (response S K t a) g = ⟪g,Lor S K t a⟫ +
      (((1-r t^4)*k^2:ℝ):ℂ)*⟪H1.toL2 g,H1.toL2 (response S K t a)⟫ := by
  have p : 0 < c S K t := by rw [c_scale e]; have := r_pos t; positivity
  have z := elliptic_form H10 (c S K t) (response S K t a) g
  rw [show elliptic H10 (c S K t) (response S K t a) = Lor S K t a from inverse_eq H10 p _] at z
  rw [ipk,z]
  change _ = ⟪H1.d g,H1.d (response S K t a)⟫ +
    (c S K t:ℂ)*⟪H1.toL2 g,H1.toL2 (response S K t a)⟫ + _
  rw [c_scale e]; push_cast; ring

theorem change_mass (hk : 0 < k) (ht : 0 ≤ t) (g u : H1) :
    ‖(((1-r t^4)*k^2:ℝ):ℂ)*⟪H1.toL2 g,H1.toL2 u⟫‖ ≤ 4*t*(n k g*n k u) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg k),
    abs_sub_comm,mul_assoc]
  have h := rpow_change ht 4
  norm_num at h
  exact mul_le_mul h (mass_pair hk u g) (by positivity) (by positivity)

theorem response_bound (hk : 0 < k) (e : k = All.sheet S K) (ht : t ∈ Icc (0:ℝ) (1/8))
    (a : Wave.Even) : n k (response S K t a) ≤ 36*β*nA k a := by
  let u := response S K t a
  have p := n_nn k u
  have q := nA_nn k a
  have bp := β_pos
  rcases p.eq_or_lt with z|z
  · change n k u ≤ _; rw [← z]; positivity
  have m : ‖ipk k u u‖ ≤ 18*β*n k u*nA k a + 4*t*(n k u*n k u) := by
    unfold u
    rw [response_test hk e]
    exact (norm_add_le _ _).trans (add_le_add (Lor_bound hk e _ _ _) (change_mass hk ht.1 _ _))
  rw [ipk_self,Complex.norm_real,Real.norm_of_nonneg (nk2_nonneg _ _),← n_sq] at m
  apply le_of_mul_le_mul_left _ z
  change n k u * n k u ≤ _
  linarith only [m,mul_le_mul_of_nonneg_right ht.2 (sq_nonneg (n k u))]

theorem response_change (hk : 0 < k) (e : k = All.sheet S K) (ht : t ∈ Icc (0:ℝ) (1/8))
    (a : Wave.Even) : n k ((response S K t a:H1)-response S K 0 a) ≤ 53144*β*t*nA k a := by
  let v := response S K t a - response S K 0 a
  have p := n_nn k v
  have q := nA_nn k a
  have bp := β_pos
  have t0 := ht.1
  rcases p.eq_or_lt with z|z
  · change n k v ≤ _; rw [← z]; positivity
  have eq : ipk k v v = (⟪v,Lor S K t a⟫-⟪v,Lor S K 0 a⟫) +
      (((1-r t^4)*k^2:ℝ):ℂ)*⟪H1.toL2 v,H1.toL2 (response S K t a)⟫ := by
    nth_rw 1 [show (v:H1) = (response S K t a:H1) - response S K 0 a from rfl]
    rw [ipk_sub_left,response_test hk e,response_test hk e,r0]; simp; ring
  have m := (congrArg norm eq).le.trans ((norm_add_le _ _).trans
    (add_le_add (Lor_change hk e t0 _ _) (change_mass hk t0 _ _)))
  rw [ipk_self,Complex.norm_real,Real.norm_of_nonneg (nk2_nonneg _ _),← n_sq] at m
  apply le_of_mul_le_mul_left _ z
  change n k v*n k v ≤ _
  linarith only [m,mul_le_mul_of_nonneg_left (response_bound hk e ht a)
    (mul_nonneg t0 p)]

end Stagnation.Grow
