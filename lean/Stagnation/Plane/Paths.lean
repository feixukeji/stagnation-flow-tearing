import Stagnation.Plane.Metric

/-! Strong differentiation in L² of translated and transported compact
tests. The neighborhood of the base time has a common support bound. -/
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
set_option maxHeartbeats 900000

theorem path_deriv {f g : ℝ → Plane → Vec} {a b : ℝ → Field}
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (ea : ∀ t, (a t : Plane → Vec) =ᵐ[volume] f t)
    (eb : ∀ t, (b t : Plane → Vec) =ᵐ[volume] g t)
    (d : ∀ x t, HasDerivAt (fun s => f s x) (g t x) t) (t : ℝ)
    {K : Set Plane} (ck : IsCompact K)
    (z : ∀ u ∈ Icc (t-1) (t+1), ∀ x ∉ K, f u x = 0 ∧ g u x = 0) :
    HasDerivAt a (b t) t := by
  let I := Icc (t-1) (t+1)
  have h : t ∈ I := ⟨by linarith,by linarith⟩
  obtain ⟨M,p⟩ := (isCompact_Icc.prod ck : IsCompact (I ×ˢ K)).exists_bound_of_continuousOn
    cg.continuousOn
  let w := fun s x => ‖slope (fun u => f u x) t s - g t x‖^2
  have e : Tendsto (fun s => ∫ x, w s x) (𝓝[≠] t) (𝓝 (∫ _ : Plane, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K.indicator (fun _ => (M+M)^2)) ?_ ?_ ?_ ?_
    · have c : ∀ u, Continuous (f u) := fun u => cf.comp
        ((continuous_const (y := u)).prodMk continuous_id)
      have k : Continuous (g t) := cg.comp ((continuous_const (y := t)).prodMk continuous_id)
      refine Eventually.of_forall fun s => Continuous.aestronglyMeasurable ?_
      unfold w
      simp only [slope_def_module]
      exact (((continuous_const (y := (s-t)⁻¹)).smul ((c s).sub (c t))).sub k).norm.pow 2
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))] with s ns hs
      refine Eventually.of_forall fun x => ?_
      unfold w
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        apply pow_le_pow_left₀ (norm_nonneg _)
        refine norm_sub_le_of_le ?_ (p (t,x) ⟨h,hx⟩)
        have l := (convex_Icc (t-1) (t+1)).norm_image_sub_le_of_norm_deriv_le
          (f := fun u => f u x) (fun u _ => (d x u).differentiableAt)
          (fun u hu => by rw [(d x u).deriv]; exact p (u,x) ⟨hu,hx⟩) h hs
        rw [slope_def_module,norm_smul,norm_inv,
          inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ns)),mul_comm]
        exact l
      simp [indicator_of_notMem hx,slope_def_module,z t h x hx,z s hs x hx]
    · exact (integrable_indicator_iff ck.measurableSet).mpr
        (integrableOn_const ck.measure_lt_top.ne)
    exact Eventually.of_forall fun x => by
      simpa only [w,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
        (((d x t).tendsto_slope.sub_const (g t x)).norm.pow 2)
  rw [integral_zero] at e
  have r := e.sqrt
  rw [Real.sqrt_zero] at r
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  refine r.congr fun s => ?_
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),Slices.norm_sq]
  congr 1
  apply integral_congr_ae
  rw [slope_def_module]
  filter_upwards [Lp.coeFn_sub ((s-t)⁻¹ • (a s-a t)) (b t),
    Lp.coeFn_smul ((s-t)⁻¹) (a s-a t),Lp.coeFn_sub (a s) (a t),ea s,ea t,eb t]
    with x i j l u v q
  simp only [w,i,j,l,u,v,q,Pi.smul_apply,Pi.sub_apply,slope_def_module]

variable {Φ : Plane → Vec}
def dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Plane) (f : Plane → E) (x : Plane) := fderiv ℝ f x a

def gen (Φ : Plane → Vec) (x : Plane) : Vec := x.1 • dr Φ x - x.2 • dy Φ x

theorem Nice.gen_nice (h : Nice Φ) : Nice (gen Φ) :=
  ⟨(contDiff_fst.smul h.r.1).sub (contDiff_snd.smul h.y.1),
    (h.r.2.smul_left (f := (Prod.fst : Plane → ℝ))).sub
      (h.y.2.smul_left (f := (Prod.snd : Plane → ℝ)))⟩

theorem Nice.move_deriv (h : Nice Φ) (z : Plane) :
    HasDerivAt (fun t : ℝ => move (t • z) (asField h))
      (asField (h.d z)) 0 := by
  let f := fun (t : ℝ) (x : Plane) => Φ (t • z+x)
  let g := fun (t : ℝ) (x : Plane) => dir z Φ (t • z+x)
  have a := h.1.continuous
  have b : Continuous (dir z Φ) := (h.d z).1.continuous
  have m {Ψ : Plane → Vec} (p : Nice Ψ) (t : ℝ) :
      (move (t • z) (asField p) : Plane → Vec) =ᵐ[volume] fun x => Ψ (t • z+x) := by
    filter_upwards [move_ae (t • z) (asField p),
      (measurePreserving_add_left volume (t • z)).quasiMeasurePreserving.ae (asField_ae p)]
        with x i j using i.trans j
  let A := Icc ((0:ℝ)-1) (0+1)
  let L := tsupport Φ ∪ tsupport (dir z Φ)
  let r := fun p : ℝ × Plane => p.2 - p.1 • z
  have l : IsCompact L := h.2.isCompact.union (h.d z).2.isCompact
  have k : IsCompact (r '' (A ×ˢ L)) := (isCompact_Icc.prod l).image (by unfold r; fun_prop)
  have e : move ((0:ℝ) • z) (asField (h.d z)) = asField (h.d z) := by rw [zero_smul,move_zero]
  refine (path_deriv (a := fun t => move (t • z) (asField h))
    (b := fun t => move (t • z) (asField (h.d z))) (f := f) (g := g)
    (by unfold Function.uncurry f; fun_prop) (by unfold Function.uncurry g; fun_prop)
    (m h) (m (h.d z)) ?_ 0 k ?_).congr_deriv e
  · intro x t
    have i := ((hasDerivAt_id' t).smul_const z).add_const x
    rw [one_smul] at i
    exact ((h.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ i
  intro t ht x hx
  have q : t • z+x ∉ L := fun i => hx ⟨(t,t • z+x),⟨ht,i⟩,by simp [r]⟩
  change Φ (t • z+x) = 0 ∧ dir z Φ (t • z+x) = 0
  exact ⟨image_eq_zero_of_notMem_tsupport (show t • z+x ∉ tsupport Φ from fun i => q (Or.inl i)),
    image_eq_zero_of_notMem_tsupport (show t • z+x ∉ tsupport (dir z Φ) from fun i => q (Or.inr i))⟩

theorem Nice.pull_deriv (h : Nice Φ) (t : ℝ) :
    HasDerivAt (fun u => pull (-u) (asField h)) (pull (-t) (asField h.gen_nice)) t := by
  let f := fun u x => Φ (sweep (-u) x)
  let g := fun u x => gen Φ (sweep (-u) x)
  have a := h.1.continuous
  have b := h.gen_nice.1.continuous
  have m {Ψ : Plane → Vec} (p : Nice Ψ) (u : ℝ) :
      (pull (-u) (asField p) : Plane → Vec) =ᵐ[volume] fun x => Ψ (sweep (-u) x) := by
    filter_upwards [pull_ae (-u) (asField p),
      (sweep_pres (-u)).quasiMeasurePreserving.ae (asField_ae p)] with x i j using i.trans j
  let L := tsupport Φ ∪ tsupport (gen Φ)
  let r := fun p : ℝ × Plane => sweep p.1 p.2
  have l : IsCompact L := h.2.isCompact.union h.gen_nice.2.isCompact
  have k : IsCompact (r '' (Icc (t-1) (t+1) ×ˢ L)) :=
    (isCompact_Icc.prod l).image (by simp only [r,sweep_eq]; fun_prop)
  refine path_deriv (a := fun u => pull (-u) (asField h))
    (b := fun u => pull (-u) (asField h.gen_nice)) (f := f) (g := g)
    (by simp only [Function.uncurry,f,sweep_eq]; fun_prop)
    (by simp only [Function.uncurry,g,sweep_eq]; fun_prop)
    (m h) (m h.gen_nice) ?_ t k ?_
  · intro x u
    have d : HasDerivAt (fun s => sweep (-s) x)
        ((sweep (-u) x).1 • ((1,0):Plane) - (sweep (-u) x).2 • ((0,1):Plane)) u := by
      simp only [sweep_eq,neg_neg]
      refine (((hasDerivAt_id' u).exp.mul_const x.1).prodMk
        ((hasDerivAt_id' u).fun_neg.exp.mul_const x.2)).congr_deriv ?_
      ext <;> simp
    refine (((h.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ d).congr_deriv ?_
    rw [map_sub,map_smul,map_smul]; rfl
  intro u hu x hx
  have q : sweep (-u) x ∉ L := fun i => hx ⟨(u,sweep (-u) x),⟨hu,i⟩,sweep_inv u x⟩
  change Φ (sweep (-u) x) = 0 ∧ gen Φ (sweep (-u) x) = 0
  exact ⟨image_eq_zero_of_notMem_tsupport (show sweep (-u) x ∉ tsupport Φ from fun i => q (Or.inl i)),
    image_eq_zero_of_notMem_tsupport (show sweep (-u) x ∉ tsupport (gen Φ) from fun i => q (Or.inr i))⟩

end Stagnation.Cartesian
