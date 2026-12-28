import Stagnation.Tensor
import Stagnation.Wave
open MeasureTheory Set Filter Topology Tearing FourierTransform
open scoped ENNReal InnerProductSpace ComplexConjugate
open Stagnation.Wave
noncomputable section
namespace Stagnation.Slices
local instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem component_inner (u v : CField) :
    ⟪u,v⟫_ℂ = ⟪coord u 0,coord v 0⟫_ℂ + ⟪coord u 1,coord v 1⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,
    ← integral_add (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (coord u 0) (coord v 0))
      (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (coord u 1) (coord v 1))]
  apply integral_congr_ae
  filter_upwards [coord_ae u 0,coord_ae v 0,coord_ae u 1,coord_ae v 1] with x a b c d
  rw [a,b,c,d,PiLp.inner_apply,Fin.sum_univ_two]

theorem sol_of_weak {b : ℝ} {v : CField}
    (h : Line.weak (coord v 0) ((-Complex.I*b:ℂ) • coord v 1)) : v ∈ solK b := by
  obtain ⟨x,f,g⟩ := Line.to_H1R h
  exact (solK_iff _ _).mpr ⟨x,⟨f,g⟩,fun _ e => H1R.toL_injective (e.1.trans f.symm)⟩

theorem gradient_orthogonal {b : ℝ} (hb : 0 < b) {u v : CField}
    (h : Line.weak (coord u 1) ((Complex.I*b:ℂ) • coord u 0)) (hv : v ∈ solK b) :
    ⟪u,v⟫_ℂ = 0 := by
  obtain ⟨x,a,c⟩ := Line.to_H1R h
  obtain ⟨y,⟨d,e⟩,-⟩ := (solK_iff _ _).mp hv
  have m := H1R.ibp_inner y x
  rw [a,c,d,e,inner_smul_left,inner_smul_right,map_mul,Complex.conj_I,Complex.conj_ofReal,
    ← mul_add,← component_inner] at m
  exact (mul_eq_zero.mp m).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hb.ne'))

theorem coord_weak {i j : Fin 2} {u : CField} {m : ℂ}
    (h : ∀ {φ}, ∀ p : ScalarTest φ,
      take i (realTest p.diff) u = m * take j (realTest p) u) :
    Line.weak (coord u i) ((-m) • coord u j) := by
  intro φ a b
  let p : ScalarTest φ := ⟨a,b⟩
  have e := h p
  change ⟪realTest p.diff,coord u i⟫_ℂ = m * ⟪realTest p,coord u j⟫_ℂ at e
  have k : ⟪realTest p.diff,coord u i⟫_ℂ + ⟪realTest p,(-m) • coord u j⟫_ℂ = 0 := by
    rw [e,inner_smul_right]; ring
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,← integral_add
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (realTest p.diff) (coord u i))
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (realTest p) ((-m) • coord u j))] at k
  refine Eq.trans (integral_congr_ae ?_) k
  filter_upwards [realTest_ae p,realTest_ae p.diff] with x u v
  rw [RCLike.inner_apply,RCLike.inner_apply,v,u,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.real_smul,Complex.real_smul]; ring

theorem ordinary_ft (u : Field) : partialFT u = 𝓕 (ordinary u) := rfl

theorem single_tensor {v : Field} {i j : Fin 2} {d : ℝ} (h : TensorZero v i j d)
    {φ : ℝ → ℝ} (p : ScalarTest φ) :
    ∀ᵐ k ∂μp, take i (realTest p.diff) (positiveFT v k) =
      (Complex.I*((2*Real.pi*k*d:ℝ):ℂ)) * take j (realTest p) (positiveFT v k) := by
  have a := mode_relation (tensor_weak h p)
  have b : (positiveFT v : ℝ → CField) =ᵐ[μp] (𝓕 (ordinary v) : Transformed) := by
    rw [← ordinary_ft]; exact positive_ae (partialFT v)
  filter_upwards [ae_restrict_of_ae a,b] with k e g
  rw [g,e,smul_apply,smul_eq_mul]
  push_cast; ring

theorem closed_take (u : CField) (i j : Fin 2) (m : ℂ) :
    IsClosed {z : LLn × LLn | take i z.1 u = m * take j z.2 u} := by
  change IsClosed {z : LLn × LLn | ⟪z.1,coord u i⟫_ℂ = m * ⟪z.2,coord u j⟫_ℂ}
  exact isClosed_eq (continuous_fst.inner (𝕜 := ℂ) (continuous_const (y := coord u i)))
    ((continuous_const (y := m)).mul (continuous_snd.inner (𝕜 := ℂ) (continuous_const (y := coord u j))))

theorem ae_countable {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    (A : Set Z) (F : ℝ → Set Z) (h : ∀ k, IsClosed (F k))
    (a : ∀ z ∈ A, ∀ᵐ k ∂μp, z ∈ F k) :
    ∀ᵐ k ∂μp, A ⊆ F k := by
  obtain ⟨T,hT,ta,at'⟩ := TopologicalSpace.exists_countable_dense_subset A
  have m : ∀ᵐ k ∂μp, ∀ z ∈ T, z ∈ F k :=
    (ae_ball_iff hT).mpr fun z hz => a _ (ta hz)
  filter_upwards [m] with k g
  exact at'.trans (closure_minimal (fun z hz => g z hz) (h k))

def pairs : Set (LLn × LLn) := {z | ∃ φ : ℝ → ℝ, ∃ p : ScalarTest φ,
    z = (realTest p.diff,realTest p)}

def okay (u : CField) (i j : Fin 2) (m : ℂ) : Set (LLn × LLn) :=
  {z | take i z.1 u = m * take j z.2 u}

theorem coord_of_pairs (u : CField) (i j : Fin 2) (m : ℂ) (h : pairs ⊆ okay u i j m) :
    Line.weak (coord u i) ((-m) • coord u j) := by
  refine @coord_weak i j u m ?_
  intro φ p
  have e := @h (realTest p.diff,realTest p) ⟨φ,p,rfl⟩
  change take i (realTest p.diff) u = m * take j (realTest p) u at e
  exact e

def testRel (v : Field) (i j : Fin 2) (d k : ℝ) :=
  okay (positiveFT v k) i j (Complex.I*((2*Real.pi*k*d:ℝ):ℂ))

theorem test_ae {v : Field} {i j : Fin 2} {d : ℝ} (h : TensorZero v i j d) (z : LLn × LLn) (hz : z ∈ pairs) :
    ∀ᵐ k ∂μp, z ∈ testRel v i j d k := by
  obtain ⟨φ,p,e⟩ := hz
  subst z
  exact single_tensor h p

theorem tensor_ae {v : Field} {i j : Fin 2} {d : ℝ} (h : TensorZero v i j d) :
    ∀ᵐ k ∂μp, pairs ⊆ testRel v i j d k :=
  ae_countable pairs (testRel v i j d)
    (fun k => closed_take (positiveFT v k) i j (Complex.I*((2*Real.pi*k*d:ℝ):ℂ))) (test_ae h)

theorem tensor_modes {v : Field} {i j : Fin 2} {d : ℝ} (h : TensorZero v i j d) :
    ∀ᵐ k ∂μp, Line.weak (coord (positiveFT v k) i)
      ((-Complex.I*((2*Real.pi*k*d:ℝ):ℂ)) • coord (positiveFT v k) j) := by
  filter_upwards [tensor_ae h] with x hx
  rw [neg_mul Complex.I]
  exact coord_of_pairs _ _ _ _ hx

end Stagnation.Slices
