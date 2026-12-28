import Stagnation.Early2.Flux

/-! A Dirichlet probe with vanishing second derivative at the boundary.
It is a linear combination of three exponentials, so the viscous test
needs no cutoff approximation. -/
open Set Filter Topology Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Early2
variable {P S K k t u b m ε M s : ℝ}

def μ (k : ℝ) := (k^2)⁻¹
def ν (k : ℝ) := 2*μ k
def α (k : ℝ) := (1-k^8)/3

theorem first (p : 0 < k) : Narrow k (μ k) := by
  have e : μ k * k^2 = 1 := inv_mul_cancel₀ (by positivity)
  exact ⟨p,e.ge,e.le.trans (by norm_num)⟩
theorem second (p : 0 < k) : Narrow k (ν k) := by
  have e : ν k * k^2 = 2 := by unfold ν μ; field_simp
  exact ⟨p,by linarith,e.le⟩
theorem mix (p : 0 < k) (l : k ≤ 1) : α k ∈ Icc (0:ℝ) 1 := by
  unfold α
  constructor <;> linarith [pow_le_one₀ p.le l (n := 8),pow_pos p 8]

def combine (k : ℝ) (f : ℝ → H1) :=
  f (k^2) - ((1+α k:ℝ):ℂ) • f (μ k) + (α k:ℂ) • f (ν k)

def secondE (m : ℝ) := (m:ℂ)^2 • E m
def testD (p : 0 < k) : H10 := ⟨combine k E, by
  rw [mem_H10,combine,H1.f_add,H1.f_sub,H1.f_smul,H1.f_smul,
    E_zero (pow_pos p _),E_zero (first p).mp,E_zero (second p).mp]
  push_cast; ring⟩

theorem second_zero (p : 0 < k) : H1.f (combine k secondE) 0 = 0 := by
  simp only [combine,secondE,H1.f_add,H1.f_sub,H1.f_smul,E_zero (pow_pos p 2),
    E_zero (first p).mp,E_zero (second p).mp,mul_one]
  have a : (k^2)^2 - (1+α k)*μ k^2 + α k*ν k^2 = 0 := by
    unfold α ν μ
    field_simp; ring
  exact_mod_cast a

def testDD (p : 0 < k) : H10 := ⟨combine k secondE,mem_H10.mpr (second_zero p)⟩
def probeL (p : 0 < k) (b : ℝ) := (b:ℂ) • testD p - testDD p

theorem E_pair (h : 0 < m) (g : H10) :
    ⟪dx H10 g,H1.d (E m)⟫_ℂ = -⟪val H10 g,H1.toL2 (secondE m)⟫_ℂ := by
  have f := H1.ibp_inner (E m) g
  rw [mem_H10.mp g.2,map_zero,zero_mul,neg_zero,E_dx h,inner_smul_right] at f
  change ⟪H1.d g,H1.d (E m)⟫_ℂ = -⟪H1.toL2 g,H1.toL2 (secondE m)⟫_ℂ
  rw [secondE,E_dx h,map_smul,inner_smul_right,inner_smul_right]
  unfold e at *
  linear_combination -(m:ℂ)*f

theorem probe_lap (p : 0 < k) (b : ℝ) :
    mass H10 (probeL p b) = elliptic H10 b (testD p) := by
  apply ext_inner_left ℂ
  intro v
  rw [mass_form,probeL,map_sub,map_smul,inner_sub_right,inner_smul_right,elliptic_form]
  suffices h : ⟪dx H10 v,H1.d (combine k E)⟫_ℂ =
      -⟪val H10 v,H1.toL2 (combine k secondE)⟫_ℂ by
    change _ - ⟪val H10 v,H1.toL2 (combine k secondE)⟫_ℂ =
      ⟪dx H10 v,H1.d (combine k E)⟫_ℂ + _
    rw [h]; ring
  simp only [combine,map_add,map_sub,map_smul,inner_add_right,inner_sub_right,inner_smul_right,
    E_pair (pow_pos p 2),E_pair (first p).mp,E_pair (second p).mp]
  ring

theorem outer_norm (p : 0 < k) : k*‖e (k^2)‖ ≤ 1 := by
  apply le_of_sq_le_sq _ one_pos.le
  rw [mul_pow,e_sq (pow_pos p _)]
  field_simp; norm_num

theorem E_pair_size (p : 0 < k) (l : k ≤ 1)
    (hm : m = k^2 ∨ Narrow k m) :
    k * ‖e m‖ ≤ 1 ∧ k * ‖H1.d (E m)‖ ≤ 2 ∧ k^4 * m^2 ≤ 4 := by
  rcases hm with rfl|a
  · have h := outer_norm p
    have f : k^2 ≤ 1 := pow_le_one₀ p.le l
    refine ⟨h,?_,?_⟩
    · rw [E_dx (pow_pos p 2),norm_smul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
      linarith only [mul_le_mul f h (by positivity) one_pos.le]
    linarith only [pow_le_one₀ p.le l (n := 8)]
  have n := a.norm
  refine ⟨(mul_le_mul_of_nonneg_left n p.le).trans (by nlinarith),?_,?_⟩
  · rw [E_dx a.mp,norm_smul,norm_neg,Complex.norm_real,Real.norm_of_nonneg a.mp.le]
    linarith only [mul_le_mul_of_nonneg_left n (mul_pos p a.mp).le,a.hi]
  linarith only [pow_le_pow_left₀ (mul_nonneg a.mp.le (sq_nonneg _)) a.hi 2]

theorem combine_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : 0 < k) (l : k ≤ 1) (F : H1 →L[ℂ] V) (f : ℝ → H1)
    {d B : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ B)
    (e : ∀ m, m = k^2 ∨ Narrow k m → d*‖F (f m)‖ ≤ B) :
    d*‖F (combine k f)‖ ≤ 4*B := by
  let c := ((1+α k:ℝ):ℂ) • F (f (μ k))
  let r := (α k:ℂ) • F (f (ν k))
  have i := (norm_add_le (F (f (k^2))-c) r).trans (add_le_add_left (norm_sub_le _ _) _)
  have a := mix p l
  simp only [c,r,norm_smul,Complex.norm_real,Real.norm_of_nonneg a.1,
    Real.norm_of_nonneg (show 0 ≤ 1+α k by linarith [a.1])] at i
  have u1 := mul_le_mul (show 1+α k ≤ 2 by linarith [a.2]) (e _ (Or.inr (first p)))
    (mul_nonneg hd (norm_nonneg _)) (by norm_num)
  have u2 := mul_le_mul a.2 (e _ (Or.inr (second p))) (mul_nonneg hd (norm_nonneg _)) one_pos.le
  simp only [combine,map_add,map_sub,map_smul]
  have j := norm_add_le (F (f (k^2))-c) r
  unfold c r at j
  linarith only [mul_le_mul_of_nonneg_left j hd,mul_le_mul_of_nonneg_left i hd,u1,u2,
    e _ (Or.inl rfl),mul_le_mul_of_nonneg_left
      (norm_sub_le (F (f (k^2))) (((1+α k:ℝ):ℂ) • F (f (μ k)))) hd]

theorem probe_size (p : 0 < k) (l : k ≤ 1) :
    k*‖val H10 (testD p)‖ ≤ 4 ∧ k*‖dx H10 (testD p)‖ ≤ 8 ∧
    k^5*‖val H10 (testDD p)‖ ≤ 16 ∧ k^5*‖dx H10 (testDD p)‖ ≤ 32 := by
  have a := combine_bound p l H1.toL2 E p.le one_pos.le (fun _ h => (E_pair_size p l h).1)
  have b := combine_bound p l H1.d E p.le (by norm_num : (0:ℝ) ≤ 2)
    (fun _ h => (E_pair_size p l h).2.1)
  have i (F : H1 →L[ℂ] L2) {B : ℝ} (hb : 0 ≤ B)
      (e : ∀ m, m = k^2 ∨ Narrow k m → k*‖F (E m)‖ ≤ B) :
      k^5*‖F (combine k secondE)‖ ≤ 4*(4*B) := by
    apply combine_bound p l F _ (by positivity) (by positivity)
    intro m hm
    rw [secondE,map_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    linarith only [mul_le_mul (E_pair_size p l hm).2.2 (e m hm) (by positivity) (by norm_num)]
  have c := i H1.toL2 one_pos.le (fun _ h => (E_pair_size p l h).1)
  have d := i H1.d (by norm_num : (0:ℝ) ≤ 2) (fun _ h => (E_pair_size p l h).2.1)
  norm_num at a b c d
  exact ⟨a,b,c,d⟩

end Stagnation.Early2
