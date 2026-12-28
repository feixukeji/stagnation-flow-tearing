import Stagnation.Early2.Probe

/-! The magnetic force paired with the probe has a nonzero limit.
The outer exponential has rate k², so its derivative is O(k) in L². -/
open Set Filter Topology Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Early2
variable {k s ε M S K t u : ℝ} {x : Tear}

theorem wr_bound (h : Flat k s M ε x) (p : 0 < k) :
    k * ‖wr s x.1‖ ≤ (4*β+10*β*(2*M+2))*ε := by
  let a := rest s x.1
  have e := h.eps.1
  have m := one_pos.trans_le h.bound
  have b := β_pos
  have j := hardy a
  change ‖weight (H1.toL2 a)‖^2 ≤ 2*‖trace (rest s x.1)‖^2 + 4*‖H1.d a‖^2 at j
  rw [rest_trace] at j
  have v : ‖weight (H1.toL2 a)‖ ≤ 2*M+2*‖H1.d a‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [j,pow_le_pow_left₀ (norm_nonneg _) h.tr 2,
      sq_nonneg M,mul_nonneg m.le (norm_nonneg (H1.d a))]
  have f : ‖field s (H1.d a)‖ ≤ β*4*‖H1.d a‖ := by
    rw [← B_field]
    apply mulL_norm_le (B_C1 s).bm (by positivity)
    intro z hz
    rw [Comoving.B,F,abs_mul,abs_of_pos b]
    exact mul_le_mul_of_nonneg_left (G_le_four (mul_pos (r_pos s) hz)) b.le
  have l := (slope_weight s (H1.toL2 a)).trans (mul_le_mul_of_nonneg_left v (by positivity))
  rw [wr_rest s x.1,wr]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add f l)) p.le).trans ?_
  have g : k*‖H1.d a‖ ≤ ε := h.der
  linarith only [mul_le_mul_of_nonneg_left g b.le,
    mul_le_mul_of_nonneg_left h.small (mul_pos b m).le]

theorem outer_wr (h : Flat k s M ε x) (p : 0 < k) :
    ‖⟪H1.d (E (k^2)),wr s x.1⟫_ℂ‖ ≤ (4*β+10*β*(2*M+2))*ε := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [E_dx (pow_pos p _),norm_smul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine le_trans ?_ (wr_bound h p)
  exact mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left (outer_norm p) p.le]) (norm_nonneg _)

def stressError (M : ℝ) :=
  4*β+10*β*(2*M+2)+3*(4*β+32*β*(10+4*M))

theorem probe_wr (h : Flat k s M ε x) (p : 0 < k) (l : k ≤ 1) :
    ‖⟪dx H10 (testD p),wr s x.1⟫_ℂ + β*r s*trace x.1‖ ≤ stressError M*ε := by
  let z := (β:ℂ)*r s*trace x.1
  let W := fun m => ⟪H1.d (E m),wr s x.1⟫_ℂ
  have j : ⟪dx H10 (testD p),wr s x.1⟫_ℂ + z =
      W (k^2) - ((1+α k:ℝ):ℂ)*(W (μ k)-z) + (α k:ℂ)*(W (ν k)-z) := by
    change ⟪H1.d (combine k E),wr s x.1⟫_ℂ + _ = _
    simp only [combine,map_add,map_sub,map_smul,inner_add_left,inner_sub_left,
      inner_smul_left,Complex.conj_ofReal,W]
    push_cast; ring
  have i := mix p l
  rw [j]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_mul,norm_mul (α k:ℂ),Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by linarith [i.1] : 0 ≤ 1+α k),Real.norm_of_nonneg i.1]
  have a := mul_le_mul (show 1+α k ≤ 2 by linarith [i.2]) (h.inner_wr (first p))
    (norm_nonneg _) (by norm_num)
  have b := mul_le_mul i.2 (h.inner_wr (second p)) (norm_nonneg _) one_pos.le
  unfold W z stressError
  linarith only [outer_wr h p,a,b]

theorem probe_field (p : 0 < k) (l : k ≤ 1) (hs : s ∈ Icc 0 (clock 1)) :
    ‖field s (val H10 (testD p))‖ ≤ 4*fieldCap := by
  have a := combine_bound p l ((field s).comp H1.toL2) E one_pos.le fieldCap_pos.le (by
    intro m hm
    rw [one_mul]
    rcases hm with rfl|h
    · exact field_E hs (pow_pos p _)
    exact field_E hs h.mp)
  rw [one_mul] at a; exact a

def forceError (M : ℝ) := stressError M+4*fieldCap

theorem probe_force (h : Scale S K t k) (hu : u ∈ Icc 0 t)
    (f : Flat k (clock u) M ε x) :
    ‖⟪testD h.k0,force Wave.Even H10 S K (clock u) x.1⟫_ℂ +
      β*r (clock u)*trace x.1‖ ≤ forceError M*ε := by
  let s := clock u
  let v := testD h.k0
  have g : ‖(c S K s:ℂ)*⟪val H10 v, field s (val Wave.Even x.1)⟫_ℂ‖ ≤ 4*fieldCap*ε := by
    rw [← B_field,← mulL_symm (B_C1 s).bm,B_field,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (c_pos h.S0 h.K0 _).le]
    have b := fieldCap_pos
    refine (mul_le_mul (h.c_le s) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (probe_field h.k0 h.k1 (h.clock_mem hu)) (norm_nonneg _)))
      (norm_nonneg _) (sq_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left f.amass b.le]
  rw [force_form,add_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add (probe_wr f h.k0 h.k1) g).trans_eq
    (by unfold forceError; ring))

theorem forceError_pos (h : 1 ≤ M) : 0 < forceError M := by
  have := β_pos; have := fieldCap_pos; have := one_pos.trans_le h
  unfold forceError stressError; positivity

end Stagnation.Early2
