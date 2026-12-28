import Stagnation.Separated

/-! The positive-frequency Fourier transform carries real solenoidal
fields onto the moving solenoidal spaces. -/
open Set MeasureTheory Filter Topology Tearing
open scoped InnerProductSpace
open Stagnation.Wave
noncomputable section
namespace Stagnation.Slices
variable {S : ℝ}

theorem longitudinal_inner (hs : 0 < S) (t : ℝ) (v w : Field) :
    ⟪v,w⟫_ℝ = 2*(δ S * length t)* (⟪longitudinal hs t v,longitudinal hs t w⟫_ℂ).re := by
  have a := longitudinal_norm hs t (v+w)
  rw [map_add,norm_add_sq_real,norm_add_sq (𝕜 := ℂ)] at a
  rw [longitudinal_norm hs t v,longitudinal_norm hs t w] at a
  simp only [RCLike.re_to_complex] at a
  linarith

theorem sol_of_modes (hs : 0 < S) (t : ℝ) (v : Field)
    (h : ∀ᵐ k ∂μp, longitudinal hs t v k ∈ solK (κ S k t)) : v ∈ sol := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro w hw
  induction hw using Submodule.span_induction with
  | zero => exact inner_zero_left _
  | add _ _ _ _ a b => rw [inner_add_left,a,b,add_zero]
  | smul _ _ _ a => rw [inner_smul_left,a,mul_zero]
  | mem w hw =>
    obtain ⟨φ,p,q,e⟩ := hw
    have z : ⟪longitudinal hs t w,longitudinal hs t v⟫_ℂ = 0 := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [transformed_grad hs t ⟨p,q⟩ e,h] with k a b using a _ b
    rw [longitudinal_inner hs t,z,Complex.zero_re,mul_zero]

theorem sol_iff (hs : 0 < S) (t : ℝ) (v : Field) :
    v ∈ sol ↔ ∀ᵐ k ∂μp, longitudinal hs t v k ∈ solK (κ S k t) :=
  ⟨transformed_sol hs t,sol_of_modes hs t v⟩

def Free (u : Raw) := u.fst ∈ sol ∧ u.snd ∈ sol

def Modes (S t : ℝ) (v : SpectrumSpace) : Prop :=
  ∀ᵐ k ∂μp, (v k).fst ∈ solK (κ S k t) ∧ (v k).snd ∈ solK (κ S k t)

theorem free_iff (hs : 0 < S) (t : ℝ) (u : Raw) :
    Free u ↔ Modes S t (transform hs t u) := by
  rw [Free,sol_iff hs t,sol_iff hs t]
  have a := split_transform hs t u
  have i := first_ae (transform hs t u)
  have j := second_ae (transform hs t u)
  rw [show first (transform hs t u) = longitudinal hs t u.fst from congrArg Prod.fst a] at i
  rw [show second (transform hs t u) = longitudinal hs t u.snd from congrArg Prod.snd a] at j
  constructor
  · rintro ⟨p,q⟩
    filter_upwards [p,q,i,j] with k h l b c
    rw [← b,← c]; exact ⟨h,l⟩
  intro h
  constructor
  · filter_upwards [i,h] with k a b using a.symm ▸ b.1
  filter_upwards [j,h] with k a b using a.symm ▸ b.2

theorem mem_bundle (S : ℝ) (v : SpectrumSpace) : v ∈ bundle S ↔ Modes S 0 v := by
  constructor
  · intro h
    filter_upwards [fiberwise (⟨v,h⟩ : bundle S)] with k e
    obtain ⟨x,hx⟩ := e
    change embed x = v k at hx
    rw [← hx]
    exact ⟨x.fst.2,x.snd.2⟩
  intro h
  filter_upwards [h] with k e
  exact ⟨WithLp.toLp 2 (⟨(v k).fst,e.1⟩,⟨(v k).snd,e.2⟩),rfl⟩

theorem include_free (u : Data) : Free (includeData u) := ⟨u.fst.2,u.snd.2⟩

theorem free_range (u : Raw) : Free u ↔ ∃ v, includeData v = u := by
  constructor
  · rintro ⟨a,b⟩; exact ⟨WithLp.toLp 2 (⟨u.fst,a⟩,⟨u.snd,b⟩),rfl⟩
  rintro ⟨v,rfl⟩
  exact include_free v

theorem include_injective : Function.Injective includeData := by
  intro u v h
  have e := includeData_norm (u-v)
  rw [map_sub,h,sub_self,norm_zero] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp e.symm)

theorem initial_mem (hs : 0 < S) (u : Data) :
    transform hs 0 (includeData u) ∈ bundle S :=
  (mem_bundle _ _).mpr ((free_iff hs 0 _).mp (include_free _))

theorem initial_onto (hs : 0 < S) (v : bundle S) :
    ∃ u : Data, transform hs 0 (includeData u) = v.val := by
  obtain ⟨x,e⟩ := (transform hs 0).surjective v.val
  have h : Free x := (free_iff hs 0 _).mpr (by rw [e]; exact (mem_bundle _ _).mp v.2)
  obtain ⟨u,rfl⟩ := (free_range _).mp h
  exact ⟨u,e⟩
end Stagnation.Slices
