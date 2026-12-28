import Stagnation.LineWeak
import Stagnation.Equations

/-! Solenoidal fields at one wave number. The normal component belongs to
H¹ on the full line and its weak derivative determines the tangential one. -/
open MeasureTheory Set Filter Topology Tearing
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
namespace Stagnation.Wave

theorem coord_mem (u : CField) (i : Fin 2) :
    MemLp (fun x => u x i) 2 (volume : Measure ℝ) := by
  have h := Lp.memLp u
  exact MemLp.of_le h ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp_aestronglyMeasurable
    h.aestronglyMeasurable) (Eventually.of_forall fun x => PiLp.norm_apply_le (u x) i)

def coord (u : CField) (i : Fin 2) : LLn := (coord_mem u i).toLp _

theorem coord_ae (u : CField) (i : Fin 2) : ∀ᵐ x ∂(volume : Measure ℝ), coord u i x = u x i :=
  (coord_mem u i).coeFn_toLp

theorem coord_ext {u v : CField} (a : coord u 0 = coord v 0) (b : coord u 1 = coord v 1) :
    u = v := by
  apply Lp.ext
  filter_upwards [coord_ae u 0,coord_ae u 1,coord_ae v 0,coord_ae v 1] with x c d e f
  ext i
  fin_cases i
  · exact c.symm.trans ((congrArg (fun w : LLn => w x) a).trans e)
  exact d.symm.trans ((congrArg (fun w : LLn => w x) b).trans f)

def pairV (p : ℂ × ℂ) : CVec := !₂[p.1,p.2]

theorem pairV_cont : Continuous pairV := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  exact continuous_snd

theorem pair_mem {f g : ℝ → ℂ} (a : MemLp f 2 volume) (b : MemLp g 2 volume) :
    MemLp (fun x => pairV (f x,g x)) 2 volume := by
  refine MemLp.of_le (a.norm.add b.norm) (pairV_cont.comp_aestronglyMeasurable
    (a.aestronglyMeasurable.prodMk b.aestronglyMeasurable)) (Eventually.of_forall fun x => ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖f x‖^2 + ‖g x‖^2 ≤ (‖f x‖ + ‖g x‖)^2
  nlinarith [norm_nonneg (f x),norm_nonneg (g x)]

theorem pair_inner (u v : CVec) :
    ⟪u,v⟫_ℂ = v 0 * conj (u 0) + v 1 * conj (u 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,RCLike.inner_apply]

theorem solK_weak {κ : ℝ} {u : CField} (h : u ∈ solK κ) :
    Line.weak (coord u 0) ((-Complex.I*κ:ℂ) • coord u 1) := by
  intro φ c b
  let ψ := fun x => (φ x:ℂ)
  have d := contDiff_infty_iff_deriv.mp c
  have e : ∀ x, deriv ψ x = Complex.ofReal (deriv φ x) :=
    fun x => (d.1 x).hasDerivAt.ofReal_comp.deriv
  have cp : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp c
  have bp : HasCompactSupport ψ := b.comp_left Complex.ofReal_zero
  have a : MemLp (gradK κ ψ) 2 volume := pair_mem
    ((contDiff_infty_iff_deriv.mp cp).2.continuous.memLp_of_hasCompactSupport bp.deriv)
    ((cp.continuous.memLp_of_hasCompactSupport bp).const_mul _)
  let w : CField := a.toLp _
  have m : ⟪w,u⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp h w (Submodule.subset_span ⟨ψ,cp,bp,a.coeFn_toLp⟩)
  rw [MeasureTheory.L2.inner_def] at m
  refine Eq.trans (integral_congr_ae ?_) m
  filter_upwards [coord_ae u 0,coord_ae u 1,Lp.coeFn_smul (-Complex.I*κ:ℂ) (coord u 1),
    a.coeFn_toLp] with x h0 h1 ha hw
  rw [pair_inner,show w x = _ from hw,h0,ha,Pi.smul_apply,h1]
  change _ = u x 0*conj (deriv ψ x) + u x 1*conj (Complex.I*κ*ψ x)
  rw [e]
  simp only [ψ,Complex.real_smul,smul_eq_mul,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem solK_iff (κ : ℝ) (u : CField) :
    u ∈ solK κ ↔ ∃! v : H1R, H1R.toL v = coord u 0 ∧
      H1R.d v = (-Complex.I * κ:ℂ) • coord u 1 := by
  constructor
  · intro h
    obtain ⟨v,hv,d⟩ := Line.to_H1R (solK_weak h)
    exact ⟨v,⟨hv,d⟩,fun w hw => H1R.toL_injective (hw.1.trans hv.symm)⟩
  rintro ⟨v,⟨hv,hd⟩,-⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro w hw
  induction hw using Submodule.span_induction with
  | zero => exact inner_zero_left _
  | add _ _ _ _ a b => rw [inner_add_left,a,b,add_zero]
  | smul _ _ _ a => rw [inner_smul_left,a,mul_zero]
  | mem w hw =>
    obtain ⟨φ,c,b,he⟩ := hw
    obtain ⟨z,hz,hz'⟩ := Line.test_lift c b
    have i := H1R.ibp_inner v z
    rw [hv,hd,inner_smul_right] at i
    rw [MeasureTheory.L2.inner_def]
    refine Eq.trans ?_ i
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,← integral_const_mul]
    simp_rw [RCLike.inner_apply]
    have a : Integrable (fun x => coord u 0 x * conj (H1R.d z x)) :=
      (LLn.memLp (coord u 0)).integrable_mul (LLn.memLp (H1R.d z)).star
    have b' : Integrable (fun x => coord u 1 x * conj (H1R.toL z x)) :=
      (LLn.memLp (coord u 1)).integrable_mul (LLn.memLp (H1R.toL z)).star
    erw [← integral_add a (b'.const_mul _)]
    apply integral_congr_ae
    filter_upwards [coord_ae u 0,coord_ae u 1,he,hz,hz'] with x h0 h1 e r s
    rw [pair_inner,e,h0,h1,r,s]
    change u x 0 * conj (deriv φ x) + u x 1 * conj (Complex.I*κ*φ x) = _
    rw [map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal]; ring

end Stagnation.Wave
