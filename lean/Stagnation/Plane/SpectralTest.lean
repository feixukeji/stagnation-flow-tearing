import Stagnation.Plane.Moving

/-! Identify the pointwise transform of a compact test with the L²
Fourier transform used for the direct integral. -/
open Set Filter Topology MeasureTheory Tearing FourierTransform
open scoped ContDiff InnerProductSpace ComplexConjugate ENNReal
open Stagnation.Wave Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
variable {S : ℝ} {Φ : Plane → Vec} {f : Plane → ℝ} {φ : ℝ → ℝ}

def asField (h : Nice Φ) : Field :=
  (h.1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) h.2).toLp _

theorem asField_ae (h : Nice Φ) : (asField h : Plane → Vec) =ᵐ[volume] Φ :=
  MemLp.coeFn_toLp _

theorem pair_eq (h : Nice Φ) (v : Field) : pair v Φ = ⟪asField h,v⟫_ℝ := by
  rw [pair,MeasureTheory.L2.inner_def]
  exact integral_congr_ae ((asField_ae h).mono fun x e => by dsimp; rw [e])

def slicePair (S t : ℝ) (f : Plane → ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  ∫ x, (f (δ S*x,Slices.length t*y):ℂ) * φ x

theorem slice_int (h : Smooth f) (p : ScalarTest φ) (S t : ℝ) :
    Integrable (slicePair S t f φ) := by
  obtain ⟨R,r,e⟩ := support_bound h.2
  have j : HasCompactSupport (fun z : Plane => (f (δ S*z.1,Slices.length t*z.2):ℂ)*φ z.1) := by
    let M := R/Slices.length t
    refine HasCompactSupport.of_support_subset_isCompact
      (p.2.isCompact.prod (isCompact_Icc (a := -M) (b := M))) ?_
    intro z hz
    constructor
    · apply subset_closure
      intro v
      exact hz (by dsimp; rw [v]; simp)
    apply abs_le.mp
    by_contra! g
    have a : R ≤ |Slices.length t*z.2| := by
      rw [abs_mul,abs_of_pos (length_pos _),mul_comm]
      exact ((div_lt_iff₀ (length_pos _)).mp g).le
    exact hz (by simp [e (δ S*z.1,Slices.length t*z.2) (Or.inr a)])
  have cf := h.1.continuous
  have cp := p.1.continuous
  have a : Integrable (fun z : Plane => (f (δ S*z.1,Slices.length t*z.2):ℂ)*φ z.1)
      (volume.prod volume) := Continuous.integrable_of_hasCompactSupport (by fun_prop) j
  exact a.integral_prod_right

theorem slice_fourier (h : Smooth f) (p : ScalarTest φ) (S k t : ℝ) :
    (𝓕 (slicePair S t f φ) : ℝ → ℂ) k =
      (Slices.length t:ℂ)⁻¹ * ∫ x, conj (proj S k t f x) * φ x := by
  let L := Slices.length t
  let a := fun x y => (f (δ S*x,L*y):ℂ)*φ x
  let b := fun y : ℝ => Complex.exp (↑(-2*Real.pi*⟪y,k⟫_ℝ)*Complex.I)
  have c := h.1.continuous
  have d := p.1.continuous
  have i : Integrable (fun z : Plane => b z.2*a z.1 z.2) (volume.prod volume) := by
    obtain ⟨R,r,e⟩ := support_bound h.2
    refine Continuous.integrable_of_hasCompactSupport (by unfold a b; fun_prop) ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (p.2.isCompact.prod (isCompact_Icc (a := -(R/L)) (b := R/L))) ?_
    intro z hz
    constructor
    · apply subset_closure
      intro v
      exact hz (by simp [a,v])
    apply abs_le.mp
    by_contra! g
    have m : R ≤ |L*z.2| := by
      rw [abs_mul,abs_of_pos (length_pos _),mul_comm]
      exact ((div_lt_iff₀ (length_pos _)).mp g).le
    exact hz (by simp [a,e (δ S*z.1,L*z.2) (Or.inr m)])
  rw [Real.fourier_eq']
  have b0 (y : ℝ) : b y = conj (phase (K k t) (L*y)) := by
    unfold b phase L Slices.length K
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      Real.inner_apply,Real.exp_neg]
    congr 1
    push_cast; field_simp
  calc
    _ = ∫ y, ∫ x, b y*a x y := by
      simp_rw [integral_const_mul]; rfl
    _ = ∫ x, ∫ y, b y*a x y := integral_integral_swap i.swap
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      have g := Measure.integral_comp_mul_left
        (fun y => conj (phase (K k t) y * f (δ S*x,y))*(φ x:ℂ)) L
      rw [abs_of_pos (inv_pos.mpr (length_pos t)),Complex.real_smul,Complex.ofReal_inv] at g
      conv_rhs at g => rw [integral_mul_const,integral_conj]
      refine Eq.trans ?_ g
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simp only [b0,a,map_mul,Complex.conj_ofReal,mul_assoc]

theorem slice_ae (hs : 0 < S) (h : Nice Φ) (i : Fin 2) (p : ScalarTest φ) (t : ℝ) :
    let v := scaleF (mode_ds hs) (length_pos t) (asField h)
    (((take i (realTest p)).compLpL 2 volume (ordinary v) : LR) : ℝ → ℂ) =ᵐ[volume]
      slicePair S t (part Φ i) φ := by
  intro v
  have e : ∀ᵐ z ∂(volume : Measure Plane), v z = Φ (scale (δ S) (Slices.length t) z) := by
    filter_upwards [scaleF_ae (mode_ds hs) (length_pos t) (asField h),
      Measure.QuasiMeasurePreserving.ae (scale_null (mode_ds hs) (length_pos t)) (asField_ae h)]
      with z a b using a.trans b
  filter_upwards [(take i (realTest p)).coeFn_compLpL (ordinary v),ordinary_ae v,product_ae e]
    with y a b d
  rw [a,take_eq i p,slicePair]
  apply integral_congr_ae
  filter_upwards [b,d] with x u w
  rw [u,w]; rfl

theorem slice_mode (hs : 0 < S) (h : Nice Φ) (i : Fin 2) (p : ScalarTest φ) (t : ℝ) :
    ∀ᵐ k ∂μp, ⟪realTest p,coord (longitudinal hs t (asField h) k) i⟫_ℂ =
      (Slices.length t:ℂ)⁻¹ * ⟪realTest p,packet hs (h.comp i) k t⟫_ℂ := by
  let v := scaleF (mode_ds hs) (length_pos t) (asField h)
  let A := take i (realTest p)
  let u := A.compLpL 2 volume (ordinary v)
  have e : (u : ℝ → ℂ) =ᵐ[volume] slicePair S t (part Φ i) φ := slice_ae hs h i p t
  have c := (memLp_congr_ae e).mp (Lp.memLp u)
  have l := F2_eq (slice_int (h.comp i) p S t) c
  rw [show c.toLp _ = u from Lp.ext (c.coeFn_toLp.trans e.symm),← fourier_scalar] at l
  have b : (longitudinal hs t (asField h) : ℝ → CField) =ᵐ[μp] (𝓕 (ordinary v) : Transformed) :=
    positive_ae (partialFT v)
  filter_upwards [ae_restrict_of_ae l,b,ae_restrict_of_ae (A.coeFn_compLpL (𝓕 (ordinary v)))]
    with k a m n
  change A (longitudinal hs t (asField h) k) = _
  rw [m,← n,a,slice_fourier (h.comp i) p,MeasureTheory.L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [packet_ae hs (h.comp i) k t,realTest_ae p] with x f g
  rw [RCLike.inner_apply,f,g,Complex.conj_ofReal]

theorem slice_coord (hs : 0 < S) (h : Nice Φ) (i : Fin 2) (t : ℝ) :
    ∀ᵐ k ∂μp, coord (longitudinal hs t (asField h) k) i =
      (Slices.length t:ℂ)⁻¹ • packet hs (h.comp i) k t := by
  let A := {w : LLn | ∃ φ, ∃ p : ScalarTest φ, w = realTest p}
  let u := fun k => coord (longitudinal hs t (asField h) k) i
  let v := fun k => (Slices.length t:ℂ)⁻¹ • packet hs (h.comp i) k t
  have g := ae_countable A (fun k => {z | ⟪z,u k⟫_ℂ = ⟪z,v k⟫_ℂ})
    (fun _ => isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) (by
        rintro _ ⟨φ,p,rfl⟩
        filter_upwards [slice_mode hs h i p t] with k a
        exact a.trans (inner_smul_right _ _ _).symm)
  filter_upwards [g] with k a
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((LLn.memLp _).locallyIntegrable (by norm_num))
    ((LLn.memLp _).locallyIntegrable (by norm_num))
  intro φ c d
  let p : ScalarTest φ := ⟨c,d⟩
  have e : ∀ z : LLn, (∫ x, φ x • z x) = ⟪realTest p,z⟫_ℂ := by
    intro z
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [realTest_ae p] with x f
    rw [RCLike.inner_apply,f,Complex.conj_ofReal,Complex.real_smul,mul_comm]
  exact (e _).trans ((show ⟪realTest p,u k⟫_ℂ = ⟪realTest p,v k⟫_ℂ from a ⟨φ,p,rfl⟩).trans
    (e _).symm)

theorem mode_pair_ae (hs : 0 < S) (h : Nice Φ) (t : ℝ) :
    ∀ᵐ k ∂μp, ∀ v : CField, modePair S k t v Φ =
      Slices.length t * ⟪longitudinal hs t (asField h) k,v⟫_ℂ := by
  have ne := Complex.ofReal_ne_zero.mpr (length_pos t).ne'
  filter_upwards [slice_coord hs h 0 t,slice_coord hs h 1 t] with k a b
  intro v
  rw [component_inner,a,b,inner_smul_left,inner_smul_left,map_inv₀,Complex.conj_ofReal,
    ← mul_add,mul_inv_cancel_left₀ ne,kernel_ip (packet_ae hs (h.comp 0) k t),
    kernel_ip (packet_ae hs (h.comp 1) k t)]
  rfl

end Stagnation.Cartesian
