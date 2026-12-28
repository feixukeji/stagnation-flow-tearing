import Stagnation.FourierDerivative

/-! From separated incompressibility tests in the scaled coordinate plane
to the one-dimensional distributional divergence condition. -/
open Set MeasureTheory Filter Topology Tearing FourierTransform
open scoped InnerProductSpace ComplexConjugate ContDiff
open Stagnation.Wave
noncomputable section
namespace Stagnation.Slices


def ScalarTest (φ : ℝ → ℝ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

variable {φ ψ : ℝ → ℝ}
theorem ScalarTest.diff (p : ScalarTest φ) : ScalarTest (deriv φ) :=
  ⟨(contDiff_infty_iff_deriv.mp p.1).2,p.2.deriv⟩
theorem ScalarTest.mem (p : ScalarTest φ) : MemLp φ 2 volume :=
  p.1.continuous.memLp_of_hasCompactSupport p.2
theorem ScalarTest.cc (p : ScalarTest φ) : MemLp (fun x => (φ x:ℂ)) 2 volume :=
  (Complex.continuous_ofReal.comp p.1.continuous).memLp_of_hasCompactSupport (p.2.comp_left Complex.ofReal_zero)
def realTest (p : ScalarTest φ) : LLn := p.cc.toLp _
theorem realTest_ae (p : ScalarTest φ) :
    ∀ᵐ x ∂(volume : Measure ℝ), realTest p x = φ x := p.cc.coeFn_toLp

def component (i : Fin 2) : CField →L[ℂ] LLn :=
  LinearMap.mkContinuous {toFun := fun u => coord u i
                          map_add' := fun a b => coord_add a b i
                          map_smul' := fun r a => coord_smul r a i} 1 (fun u => by
    change ‖coord u i‖ ≤ 1*‖u‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [coord_ae u i] with x h
    rw [h,one_mul]; exact PiLp.norm_apply_le _ _)

def take (i : Fin 2) (g : LLn) : CField →L[ℂ] ℂ :=
  (innerSL ℂ g).comp (component i)

theorem take_eq (i : Fin 2) (p : ScalarTest φ) (u : CField) :
    take i (realTest p) u = ∫ x, u x i * (φ x:ℂ) := by
  change ⟪realTest p,coord u i⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [realTest_ae p,coord_ae u i] with x a b
  rw [a,b,RCLike.inner_apply,Complex.conj_ofReal]

def ordinary (v : Field) : Transformed := injectReal (fubini Vec v)

theorem ordinary_ae (v : Field) : ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
    ordinary v y x = includeV (v (x,y)) := by
  have e : Represents v (fubini Vec v) := curry_ae v
  filter_upwards [inc.coeFn_compLpL (fubini Vec v),e] with y a c
  change ∀ᵐ x ∂(volume : Measure ℝ), injectReal (fubini Vec v) y x = _
  rw [show injectReal (fubini Vec v) y = _ from a]
  filter_upwards [includeV.coeFn_compLpL (fubini Vec v y),c] with x a b
  exact a.trans (congrArg includeV b)

def testProduct (φ ψ : ℝ → ℝ) (i : Fin 2) (v : Field) (z : Plane) :=
  φ z.1 * ψ z.2 * v z i

theorem component_mem (v : Field) (i : Fin 2) :
    MemLp (fun x => v x i) 2 (volume : Measure Plane) :=
  MemLp.of_le (Lp.memLp v)
    ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable)
    (Eventually.of_forall fun x => PiLp.norm_apply_le (v x) i)

theorem product_int (p : ScalarTest φ) (q : ScalarTest ψ) (i : Fin 2) (v : Field) :
    Integrable (testProduct φ ψ i v) := by
  have m : MemLp (fun z : Plane => φ z.1 * ψ z.2) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      ((p.1.continuous.comp continuous_fst).mul (q.1.continuous.comp continuous_snd)).aestronglyMeasurable).mpr ?_
    simp only [Pi.mul_apply,norm_mul,mul_pow]
    exact p.mem.norm.integrable_sq.mul_prod q.mem.norm.integrable_sq
  exact m.integrable_mul (component_mem v i)

theorem product_pair (p : ScalarTest φ) (q : ScalarTest ψ) (i : Fin 2) (v : Field) :
    (∫ y, ψ y • (take i (realTest p)).compLpL 2 volume (ordinary v) y) =
      ((∫ z, testProduct φ ψ i v z : ℝ):ℂ) := by
  have g : Integrable (fun z : Plane => (testProduct φ ψ i v z:ℂ)) ((volume : Measure ℝ).prod volume) := (product_int p q i v).ofReal
  rw [← integral_complex_ofReal,Measure.volume_eq_prod ℝ ℝ,integral_prod_symm _ g]
  apply integral_congr_ae
  filter_upwards [ordinary_ae v,(take i (realTest p)).coeFn_compLpL (ordinary v)]
    with y a b
  rw [b,take_eq i p,← integral_smul]
  apply integral_congr_ae
  filter_upwards [a] with x e
  rw [e]
  change ψ y • ((v (x,y) i : ℂ) * φ x) = ((φ x * ψ y * v (x,y) i:ℝ):ℂ)
  rw [Complex.real_smul]; push_cast; ring

def TensorZero (v : Field) (i j : Fin 2) (d : ℝ) : Prop :=
  ∀ φ ψ : ℝ → ℝ, ScalarTest φ → ScalarTest ψ →
    (∫ z, testProduct (deriv φ) ψ i v z) + d * (∫ z, testProduct φ (deriv ψ) j v z) = 0

theorem tensor_weak {v : Field} {i j : Fin 2} {d : ℝ} (h : TensorZero v i j d)
    (p : ScalarTest φ) :
    Line.weak (((d:ℂ) • take j (realTest p)).compLpL 2 volume (ordinary v))
      ((take i (realTest p.diff)).compLpL 2 volume (ordinary v)) := by
  let a := (take i (realTest p.diff)).compLpL 2 volume (ordinary v)
  let b := (take j (realTest p)).compLpL 2 volume (ordinary v)
  let c := ((d:ℂ) • take j (realTest p)).compLpL 2 volume (ordinary v)
  intro ψ cp sp
  have q : ScalarTest ψ := ⟨cp,sp⟩
  have ia := (Lp.memLp a).locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport cp.continuous sp
  have ib := (Lp.memLp c).locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport
    q.diff.1.continuous q.diff.2
  have e : (∫ y, deriv ψ y • c y) = (d:ℂ) * ((∫ y, testProduct φ (deriv ψ) j v y : ℝ):ℂ) := by
    rw [← product_pair p q.diff,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [((d:ℂ) • take j (realTest p)).coeFn_compLpL (ordinary v),
      (take j (realTest p)).coeFn_compLpL (ordinary v)] with y l r
    unfold c
    rw [l,r,smul_apply,smul_eq_mul,Complex.real_smul,Complex.real_smul]; ring
  change ∫ y, deriv ψ y • c y + ψ y • a y = 0
  rw [integral_add ib ia,e]
  unfold a
  rw [product_pair p.diff q,add_comm,← Complex.ofReal_mul,← Complex.ofReal_add,h φ ψ p q]
  rfl

end Stagnation.Slices
