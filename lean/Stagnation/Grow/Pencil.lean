import Stagnation.Grow.Coordinates
import Stagnation.Index
import Stagnation.Dilation
import Tearing.Vsp

/-! §5. Use v = βz, so the mismatch is a-Gv and the spectral
parameter of the quadratic pencil is λ, not the dimensional rate s.
The two actual domains use the graph norm only for positive viscosity. -/
open Tearing Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Stagnation.Grow
local notation "⟪" x ", " y "⟫" => inner ℂ x y

structure Domain (P k : ℝ) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] where
  j : X →L[ℂ] HH
  lap : X →L[ℂ] L2
  inj : Function.Injective j
  pure : ∀ a : H1, ∃ U : X, j U = HH.mk a 0 ∧ lap U = 0
  bound : ∃ C > 0, ∀ U, ‖U‖^2 ≤ C * (‖j U‖^2 + P*‖lap U‖^2)

def inviscid (k : ℝ) : Domain 0 k HH where
  j := ContinuousLinearMap.id ℂ HH
  lap := 0
  inj := Function.injective_id
  pure a := ⟨HH.mk a 0,rfl,rfl⟩
  bound := ⟨1,one_pos,by simp⟩

def viscous {P : ℝ} (hp : 0 < P) (k : ℝ) : Domain P k HV where
  j := HV.j
  lap := HV.Lx k
  inj := fun _ _ => HV.ext_j
  pure a := ⟨HV.mk a 0 0 (by simp),rfl,by simp [HV.Lx_apply]⟩
  bound := by
    let c := max (2+2*k^4) (2/P)
    have e : 2+2*k^4 ≤ c := le_max_left _ _
    have h : 2 ≤ c * P := (div_le_iff₀ hp).mp (le_max_right _ _)
    refine ⟨c,lt_of_lt_of_le (by positivity) e,fun U => (HV.norm_le k U).trans ?_⟩
    rw [mul_add,← mul_assoc c P]
    exact add_le_add (mul_le_mul_of_nonneg_right e (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem null_bound {k : ℝ} (hk : 0 < k) (u : H1) (hu : A u = 0) :
    k^2/(k^2+11) * nk2 k u ≤ Qr k u := by
  have h := q_diagonal k u
  simp only [hu,mul_zero,Complex.zero_re,sub_zero] at h
  have b : k^2 * ‖H1.toL2 u‖^2 ≤ Qr k u := by linarith [rest_nn u]
  have a := mul_le_mul_of_nonneg_left (abs_le.mp (Vq_abs_le u)).2 (sq_nonneg k)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold Qr at *
  linarith

def mismatch : HH →L[ℂ] L2 :=
  H1.toL2.comp HH.p1 - (mulL G).comp (H1.toL2.comp HH.x)

theorem mismatch_eq (u : HH) :
    mismatch u = H1.toL2 (HH.p1 u) - mulL G (H1.toL2 (HH.x u)) := rfl

theorem mismatch_pos {k : ℝ} (hk : 0 < k) {u : HH} (hu : u ≠ 0) :
    0 < ‖mismatch u‖^2 ∨ 0 < nk2 k (HH.x u) := by
  by_cases h : HH.x u = 0
  · left
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro e
    rw [mismatch_eq,h,map_zero,map_zero,sub_zero] at e
    apply hu
    exact HH.ext' (H1.toL2_injective (by rw [e,map_zero,map_zero])) (by rw [h,map_zero])
  have := norm_pos_iff.mpr h
  exact Or.inr (lt_of_lt_of_le (mul_pos (lt_min one_pos (by positivity)) (by positivity))
    (nk2_ge (k := k) (HH.x u)))

namespace Domain
variable {P k d l : ℝ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] (D : Domain P k X)

def mean := A.comp (HH.p1.comp D.j)
def flux := HH.p1.comp D.j
def disp := HH.x.comp D.j
def gap := mismatch.comp D.j

def base : X →L[ℂ] X := D.flux.adjoint.comp ((QOp k).comp D.flux)
def first (d : ℝ) : X →L[ℂ] X :=
  ((1/d^2 : ℝ) : ℂ) • D.gap.adjoint.comp D.gap +
  ((P*d^4 : ℝ) : ℂ) • D.lap.adjoint.comp D.lap
def second (d : ℝ) : X →L[ℂ] X :=
  ((d^2 : ℝ) : ℂ) • D.disp.adjoint.comp ((LapOp k).comp D.disp)

def pencil (d : ℝ) := BT D.base (D.first d) (D.second d)
def minimum (d : ℝ) := Bar.m D.base (D.first d) (D.second d) D.mean
def cost (d l : ℝ) (U : X) := Qr k (D.flux U) + l * (1/d^2*‖D.gap U‖^2 +
  P*d^4*‖D.lap U‖^2) + l^2 * (d^2 * nk2 k (D.disp U))

theorem base_eq (U W : X) : ⟪W,D.base U⟫ = Q k (D.flux U) (D.flux W) := by
  rw [base,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply,inner_QOp]

theorem first_eq (d : ℝ) (U W : X) : ⟪W,D.first d U⟫ =
    ((1/d^2 : ℝ) : ℂ) * ⟪D.gap W,D.gap U⟫ + ((P*d^4 : ℝ) : ℂ) * ⟪D.lap W,D.lap U⟫ := by
  simp only [first,add_apply,smul_apply,inner_add_right,inner_smul_right,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

theorem second_eq (d : ℝ) (U W : X) :
    ⟪W,D.second d U⟫ = ((d^2 : ℝ) : ℂ) * ipk k (D.disp U) (D.disp W) := by
  simp only [second,smul_apply,inner_smul_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,inner_LapOp]

theorem real_first (d : ℝ) (U : X) : (⟪U,D.first d U⟫).re =
    1/d^2*‖D.gap U‖^2 + P*d^4*‖D.lap U‖^2 := by
  rw [first_eq,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  change _ * (((‖D.gap U‖:ℂ)^2).re) + _ * (((‖D.lap U‖:ℂ)^2).re) = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow]; rfl

theorem real_second (d : ℝ) (U : X) :
    (⟪U,D.second d U⟫).re = d^2*nk2 k (D.disp U) := by
  rw [second_eq,ipk_self,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem cost_eq (d l : ℝ) (U : X) :
    BE D.base (D.first d) (D.second d) l U = D.cost d l U := by
  rw [BE,base_eq,Qs_self,Complex.ofReal_re,real_first,real_second]; rfl

theorem coercive (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (hl : 0 < l) :
    ∃ c > 0, ∀ U : X, D.mean U = 0 → c * ‖U‖^2 ≤ D.cost d l U := by
  obtain ⟨C,hC,b⟩ := D.bound
  let a := min (k^2/(k^2+11)) (l^2*d^2)
  let m := min 1 (k^2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  let c := min (a*m) (l*d^4)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c/C,by positivity,fun U hu => ?_⟩
  have r : ‖D.j U‖^2 = ‖D.flux U‖^2 + ‖D.disp U‖^2 := HH.norm_sq _
  have u : a*m * ‖D.flux U‖^2 ≤ Qr k (D.flux U) := by
    rw [mul_assoc]
    exact (mul_le_mul (min_le_left _ _) (nk2_ge _) (by positivity) (by positivity)).trans
      (null_bound hk _ hu)
  have v : a*m * ‖D.disp U‖^2 ≤ l^2*d^2*nk2 k (D.disp U) := by
    rw [mul_assoc]
    exact mul_le_mul (min_le_right _ _) (nk2_ge _) (by positivity) (by positivity)
  have w := mul_le_mul_of_nonneg_right (show c ≤ l*d^4 from min_le_right _ _)
    (show 0 ≤ P*‖D.lap U‖^2 by positivity)
  have z := mul_le_mul_of_nonneg_right (show c ≤ a*m from min_le_left _ _) (sq_nonneg ‖D.j U‖)
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  have q := mul_le_mul_of_nonneg_left (b U) hc.le
  rw [r] at q z
  rw [mul_add (a*m)] at z
  unfold cost
  linarith only [q,mul_le_mul_of_nonneg_right (add_le_add (z.trans (add_le_add u v)) w) hC.le,
    show 0 ≤ C*l*(1/d^2*‖D.gap U‖^2) by positivity]

theorem bar (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) :
    Bar D.base (D.first d) (D.second d) D.mean where
  sQ U W := by rw [base_eq,base_eq,Qs_conj]
  s1 U W := by simp only [first_eq,map_add,map_mul,Complex.conj_ofReal,inner_conj_symm]
  s2 U W := by rw [second_eq,second_eq,map_mul,Complex.conj_ofReal,ipk_conj]
  p1 U := by rw [real_first]; positivity
  p2 U := by rw [real_second]; exact mul_nonneg (sq_nonneg _) (nk2_nonneg _ _)
  dp U hu := by
    rw [real_first,real_second]
    have z : D.j U ≠ 0 := fun h => hu (D.inj (h.trans (map_zero D.j).symm))
    rcases mismatch_pos hk z with h|h
    · change 0 < ‖D.gap U‖^2 at h
      left; exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) h) (by positivity)
    exact Or.inr (mul_pos (by positivity) h)
  un := by
    obtain ⟨U,h,-⟩ := D.pure profile
    exact ⟨U,by simp [mean,h]⟩
  co l hl := by
    obtain ⟨c,hc,e⟩ := D.coercive hp hk hd hl
    refine ⟨c,hc,fun U hu => ?_⟩
    change c*‖U‖^2 ≤ BE _ _ _ _ _
    rw [cost_eq]; exact e U hu

theorem least (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (hl : 0 < l) :
    IsLeast (D.cost d l '' {U | D.mean U = 1}) (D.minimum d l) := by
  have h := (D.bar hp hk hd).m_isLeast hl
  rw [show BE D.base (D.first d) (D.second d) l = D.cost d l from funext (D.cost_eq d l)] at h
  exact h

end Domain
end Stagnation.Grow
