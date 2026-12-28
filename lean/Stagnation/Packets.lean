import Stagnation.Uniform

/-! Passing from individual positive frequencies to the energy integral of
one parity. The variable z is log K₀, with density exp z. There is a further
factor exp t for the moving longitudinal coordinate. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation.Comoving

variable (X Y : Submodule ℂ H1) [CompleteSpace X] [CompleteSpace Y]
variable {S P t : ℝ}

def freq (z : ℝ) : Freq := ⟨Real.exp z, Real.exp_pos _⟩
theorem freq_cont : Continuous freq := Real.continuous_exp.subtype_mk _

theorem clock_nonneg (ht : 0 ≤ t) : 0 ≤ clock t :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by norm_num)

def sectionOp (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (z : ℝ) : X × Y →L[ℂ] X × Y :=
  let T := clock t + 1
  let hT : 0 < T := add_pos_of_nonneg_of_pos (clock_nonneg ht) one_pos
  let u : Icc 0 T := ⟨clock t,clock_nonneg ht, le_add_of_nonneg_right one_pos.le⟩
  (ContinuousMap.evalCLM ℂ u).comp (solution X Y P hs hT (freq z))

theorem section_cont (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) :
    Continuous (sectionOp X Y P hs ht) := by
  unfold sectionOp
  exact continuous_const.clm_comp ((solution_cont X Y P hs _).comp freq_cont)

theorem section_spec (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (z : ℝ)
    {x : X × Y} {u : ℝ → X × Y} (h : Differential X Y P S (Real.exp z) x u) :
    sectionOp X Y P hs ht z x = u (clock t) :=
  solution_spec X Y hp hs (add_pos_of_nonneg_of_pos (clock_nonneg ht) one_pos)
    (freq z) x u h ⟨clock t,clock_nonneg ht,le_add_of_nonneg_right one_pos.le⟩

variable {X Y}

/-- Spectral energy per logarithmic interval, up to a time-independent
normalization. -/
def density (S t z : ℝ) (u : X × Y) :=
  Real.exp z * Real.exp t * physicalSq S (Real.exp z) t u

theorem density_nonneg (S t z : ℝ) (u : X × Y) : 0 ≤ density S t z u := by
  have p : 0 ≤ c S (Real.exp z) (clock t) := sq_nonneg _
  exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
    (add_nonneg (en_nonneg p _) (en_nonneg p _)))

theorem density_zero (S t z : ℝ) : density S t z (0 : X × Y) = 0 := by
  simp [density,physicalSq,total,en]

theorem density_cont (S t : ℝ) :
    Continuous (fun p : ℝ × (X × Y) => density S t p.1 p.2) := by
  have cc : Continuous (fun p : ℝ × (X × Y) => c S (Real.exp p.1) (clock t)) := by
    unfold c; fun_prop
  exact ((Real.continuous_exp.comp continuous_fst).mul continuous_const).mul
    (continuous_const.mul ((en_cont cc continuous_snd.fst).add
      (en_cont cc continuous_snd.snd)))

def evolveSection (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (x : ℝ → X × Y) (z : ℝ) :=
  sectionOp X Y P hs ht z (x z)

def packetEnergy (S t : ℝ) (x : ℝ → X × Y) := ∫ z, density S t z (x z)

def Admissible (S t : ℝ) (x : ℝ → X × Y) : Prop :=
  AEStronglyMeasurable x volume ∧ Integrable (fun z => density S t z (x z))

theorem density_bound (hX : H10 ≤ X) (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t)
    (z : ℝ) (x : X × Y) :
    density S t z (sectionOp X Y P hs ht z x) ≤
    (Real.exp t * Real.exp (t + 2*crude S*clock t)) * density S 0 z x := by
  obtain ⟨E,hE,-⟩ := wellposed X Y hp hs (Real.exp_pos z)
  rw [section_spec X Y hp hs ht z (hE x),density,density,Real.exp_zero]
  exact (mul_le_mul_of_nonneg_left (frequency_uniform hX hp hs (Real.exp_pos z) (hE x) ht)
    (by positivity : 0 ≤ Real.exp z * Real.exp t)).trans_eq (by ring)

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem evolves_packet (hX : H10 ≤ X) (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t)
    {x : ℝ → X × Y} (hx : Admissible S 0 x) : Admissible S t (evolveSection P hs ht x) := by
  have c : Continuous (fun p : ℝ × (X × Y) => sectionOp X Y P hs ht p.1 p.2) :=
    ((section_cont X Y P hs ht).comp continuous_fst).clm_apply continuous_snd
  have m := (continuous_id (X := ℝ)).aestronglyMeasurable (μ := volume)
  have y := c.comp_aestronglyMeasurable (m.prodMk hx.1)
  have b := (density_cont (X := X) (Y := Y) S t).comp_aestronglyMeasurable (m.prodMk y)
  refine ⟨y, (hx.2.const_mul (Real.exp t * Real.exp (t + 2*crude S*clock t))).mono' b ?_⟩
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (density_nonneg _ _ _ _)]
  exact density_bound hX hp hs ht z (x z)

set_option maxHeartbeats 500000 in
theorem strict_band (P : ℝ) (hs : 0 < S) (ht : 0 ≤ t) (x : X × Y) {z d : ℝ}
    (h : d * density S 0 z x < density S t z (sectionOp X Y P hs ht z x)) :
    ∃ y : ℝ → X × Y, Admissible S 0 y ∧
      d * packetEnergy S 0 y < packetEnergy S t (evolveSection P hs ht y) := by
  let f := fun u => density S t u (sectionOp X Y P hs ht u x)
  let g := fun u => density S 0 u x
  have cf0 := (density_cont (X := X) (Y := Y) S t).comp ((continuous_id (X := ℝ)).prodMk
    ((section_cont X Y P hs ht).clm_apply (continuous_const (y := x))))
  have cg0 := (density_cont (X := X) (Y := Y) S 0).comp ((continuous_id (X := ℝ)).prodMk (continuous_const (y := x)))
  have cf : Continuous f := cf0.congr (fun _ => rfl)
  have cg : Continuous g := cg0.congr (fun _ => rfl)
  obtain ⟨K,hK,hz,hsub⟩ := exists_compact_subset (isOpen_lt ((continuous_const (y := d)).mul cg) cf)
    (show z ∈ {u | d*g u < f u} from h)
  let y := K.indicator fun _ => x
  have a : (fun u => density S 0 u (y u)) = K.indicator g := by
    funext u
    by_cases hu : u ∈ K <;> simp [y,hu,g,density_zero]
  have b : (fun u => density S t u (evolveSection P hs ht y u)) = K.indicator f := by
    funext u
    by_cases hu : u ∈ K <;> simp [evolveSection,y,hu,f,density_zero]
  have gf : IntegrableOn g K := cg.continuousOn.integrableOn_compact hK
  have ff : IntegrableOn f K := cf.continuousOn.integrableOn_compact hK
  refine ⟨y,⟨aestronglyMeasurable_const.indicator hK.measurableSet,
    by rw [a]; exact (integrable_indicator_iff hK.measurableSet).mpr gf⟩,?_⟩
  unfold packetEnergy
  rw [a,b,integral_indicator hK.measurableSet, integral_indicator hK.measurableSet,
    ← integral_const_mul,← sub_pos,← integral_sub ff (gf.const_mul d)]
  apply (integral_pos_iff_support_of_nonneg_ae _ (ff.sub (gf.const_mul d))).mpr
  · have sub : K ⊆ Function.support (f - fun u => d*g u) := fun u hu =>
      (sub_pos.mpr (hsub hu)).ne'
    apply lt_of_lt_of_le _ (measure_mono sub)
    rw [Measure.restrict_apply_self]
    exact (isOpen_interior.measure_pos volume ⟨z,hz⟩).trans_le (measure_mono interior_subset)
  filter_upwards [ae_restrict_mem hK.measurableSet] with u hu
  exact (sub_pos.mpr (hsub hu)).le

theorem packet_bound_iff (hX : H10 ≤ X) (hp : 0 ≤ P) (hs : 0 < S) (ht : 0 ≤ t) (d : ℝ) :
    (∀ x : ℝ → X × Y, Admissible S 0 x →
      packetEnergy S t (evolveSection P hs ht x) ≤ d*packetEnergy S 0 x) ↔
    ∀ (z : ℝ) (v : X × Y), density S t z (sectionOp X Y P hs ht z v) ≤ d*density S 0 z v := by
  constructor
  · intro h z v
    by_contra! k
    obtain ⟨x,hx,e⟩ := strict_band P hs ht v k
    exact e.not_ge (h x hx)
  intro h x hx
  rw [packetEnergy,packetEnergy,← integral_const_mul]
  exact integral_mono (evolves_packet hX hp hs ht hx).2 (hx.2.const_mul d) fun z => h z _

end Stagnation.Comoving
