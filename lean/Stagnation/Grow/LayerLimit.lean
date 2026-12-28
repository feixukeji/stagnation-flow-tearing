import MathlibImports
import Stagnation.Grow.Rescale

/-! Identification of layer limits, including closure of the second
derivative constraint exactly when P is positive. -/
open Tearing Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Grow

def Regular {P k : ℝ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (D : Domain P k X) : Prop :=
  ∀ U, ∃ v' : H1, (P = 0 → v' = 0) ∧ (P ≠ 0 → H1.toL2 v' = H1.d (D.disp U)) ∧
    ‖H1.d v'‖^2 ≤ ‖D.lap U‖^2

theorem regular_inviscid (k : ℝ) : Regular (inviscid k) :=
  fun U => ⟨0,fun _ => rfl,fun h => False.elim (h rfl),by simp [inviscid]⟩

theorem regular_viscous {P : ℝ} (hp : 0 < P) (k : ℝ) : Regular (viscous hp k) :=
  fun U => ⟨HV.x1 U,fun h => False.elim (hp.ne' h),fun _ => HV.x1_eq U,visc_lap_bound k U⟩

variable {ι : Type*} {F : Ultrafilter ι} {d : ι → ℝ}

theorem G_inner (hd : Tendsto d F (𝓝 0)) (dp : ∀ᶠ i in F, 0 < d i)
    {x : ι → ℝ} {y : ℝ} (t : Tendsto x F (𝓝 y)) :
    Tendsto (fun i => G (d i*x i)/d i) F (𝓝 y) := by
  have e := hd.mul t
  rw [zero_mul] at e
  have a := t.mul ((continuousAt_dslope_same.mpr (G_deriv 0).differentiableAt).tendsto.comp e)
  rw [dslope_same,dG_eq,zero_mul,sub_zero,mul_one] at a
  refine a.congr' ?_
  filter_upwards [dp] with i hi
  have b := sub_smul_dslope G 0 (d i*x i)
  rw [sub_zero,G_zero,sub_zero,smul_eq_mul] at b
  simp only [Function.comp_apply]
  rw [eq_div_iff hi.ne',← b]; ring

theorem layer_flux {U : ι → HH} (hd : Tendsto d F (𝓝 0)) (dp : ∀ᶠ i in F, 0 < d i)
    (hu : ∀ᶠ i in F, A (HH.p1 (U i)) = 1) {z : ℂ} {g w q : L2}
    (hp : Tendsto (fun i => p (HH.p1 (U i))/d i) F (𝓝 z))
    (hg : Weak F (fun i => rescale (d i) (H1.d (err (HH.p1 (U i))))) g)
    (hw : Weak F (fun i => wcoord (d i) (mismatch (U i))) w)
    (hq : Weak F (fun i => qcoord (d i) (HH.x (U i))) q) :
    ∀ᵐ x ∂μp, w x = z + x + prim g x - x*prim q x := by
  let f := fun i x => p (HH.p1 (U i))/d i + prim (rescale (d i) (H1.d (err (HH.p1 (U i))))) x +
    ((G (d i*x)/d i:ℝ):ℂ)*(1-prim (qcoord (d i) (HH.x (U i))) x)
  have c (u : L2) : Continuous (prim u) := prim_continuous (L2.memLp _)
  refine hw.identify (f := f) ?_ ?_ ?_ ?_
  · exact ((continuous_const.add Complex.continuous_ofReal).add (c g)).sub
      (Complex.continuous_ofReal.mul (c q))
  · intro i
    exact (continuous_const.add (c _)).add ((Complex.continuous_ofReal.comp
      ((G_cont.comp (continuous_const.mul continuous_id)).div_const _)).mul
        (continuous_const.sub (c _)))
  · filter_upwards [dp,hu] with i hi he using mismatch_value hi (U i) he
  intro x y t h
  have l := (hp.add (hg.moving t h)).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (G_inner hd dp t)).mul
      ((hq.moving t h).const_sub (1:ℂ)))
  convert l using 2
  · rfl
  ring

theorem layer_visc {v v' : ι → H1} (dp : ∀ᶠ i in F, 0 < d i)
    (he : ∀ᶠ i in F, H1.toL2 (v' i) = H1.d (v i)) {q r : L2}
    (hq : Weak F (fun i => qcoord (d i) (v i)) q)
    (hr : Weak F (fun i => rcoord (d i) (v' i)) r) :
    ∃ c : ℂ, ∀ᵐ x ∂μp, q x = c + prim r x := by
  obtain ⟨B,b⟩ := hq.bound
  obtain ⟨C,c⟩ := hr.bound
  have t : ∀ᶠ i in F, ‖(d i:ℂ)*p (v' i)‖ ≤ √(B^2+C^2) := by
    filter_upwards [dp,he,b,c] with i hi e a j
    apply Real.le_sqrt_of_sq_le
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hi.le,mul_pow,p_apply]
    have u := pow_le_pow_left₀ (norm_nonneg _) a 2
    have w := pow_le_pow_left₀ (norm_nonneg _) j 2
    rw [qcoord_sq hi,← e] at u
    rw [rcoord_sq hi] at w
    linarith only [u,w,mul_le_mul_of_nonneg_left (H1.f_norm_sq_le (v' i) le_rfl) (sq_nonneg (d i)),
      mul_nonneg hi.le (sq_nonneg (‖H1.toL2 (v' i)‖ - d i*‖H1.d (v' i)‖))]
  obtain ⟨a,l⟩ := bounded_lim t
  refine ⟨a,hq.identify (f := fun i x => (d i:ℂ)*p (v' i)+prim (rcoord (d i) (v' i)) x)
    (continuous_const.add (prim_continuous (L2.memLp _)))
    (fun _ => continuous_const.add (prim_continuous (L2.memLp _))) ?_
    (fun _ _ tx hx => l.add (hr.moving tx hx))⟩
  filter_upwards [dp,he] with i hi e using second_value hi e

variable {P : ℝ}

theorem layer_limit {U : ι → HH} {v' : ι → H1} (hd : Tendsto d F (𝓝 0))
    (dp : ∀ᶠ i in F, 0 < d i) (hu : ∀ᶠ i in F, A (HH.p1 (U i)) = 1)
    (reg : ∀ᶠ i in F, (P = 0 → v' i = 0) ∧
      (P ≠ 0 → H1.toL2 (v' i) = H1.d (HH.x (U i))))
    {C : ℝ} (b : ∀ᶠ i in F, ‖p (HH.p1 (U i))/d i‖ ≤ C ∧
      ‖rescale (d i) (H1.d (err (HH.p1 (U i))))‖^2 ≤ C ∧
      ‖wcoord (d i) (mismatch (U i))‖^2 ≤ C ∧
      ‖qcoord (d i) (HH.x (U i))‖^2 ≤ C ∧ ‖rcoord (d i) (v' i)‖^2 ≤ C) :
    ∃ L : Layer P,
      Tendsto (fun i => p (HH.p1 (U i))/d i) F (𝓝 L.p) ∧
      Weak F (fun i => rescale (d i) (H1.d (err (HH.p1 (U i))))) L.g ∧
      Weak F (fun i => wcoord (d i) (mismatch (U i))) L.w ∧
      Weak F (fun i => qcoord (d i) (HH.x (U i))) L.q ∧
      Weak F (fun i => rcoord (d i) (v' i)) L.r := by
  obtain ⟨z,hp⟩ := bounded_lim (b.mono fun _ h => h.1)
  obtain ⟨g,hg⟩ := weak_lim (b.mono fun _ h => h.2.1)
  obtain ⟨w,hw⟩ := weak_lim (b.mono fun _ h => h.2.2.1)
  obtain ⟨q,hq⟩ := weak_lim (b.mono fun _ h => h.2.2.2.1)
  obtain ⟨r,hr⟩ := weak_lim (b.mono fun _ h => h.2.2.2.2)
  have vi := fun h : P ≠ 0 =>
    layer_visc dp (reg.mono fun _ e => e.2 h) hq hr
  have inv : P = 0 → r = 0 := by
    intro h
    have l : ‖r‖^2 ≤ 0 := hr.lower (tendsto_const_nhds (x := (0:ℝ))) (by
      filter_upwards [reg,dp] with i e hi
      rw [rcoord_sq hi,e.1 h,map_zero,norm_zero]; simp)
    exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  exact ⟨⟨z,g,w,q,r,layer_flux hd dp hu hp hg hw hq,vi,inv⟩,hp,hg,hw,hq,hr⟩

end Stagnation.Grow
