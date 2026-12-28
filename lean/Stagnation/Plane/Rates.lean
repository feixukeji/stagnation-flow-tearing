import Stagnation.Plane.Transport

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Stagnation.Slices
noncomputable section
namespace Stagnation.Cartesian
variable {Φ : Plane → Vec} {S t : ℝ}

theorem Nice.stretch_ip (h : Nice Φ) (σ ν t : ℝ) (v : Field) :
    ⟪D t (J (pull (-t) (asField h))) + asField (h.gen_nice.push t),v⟫_ℝ +
      pair v (stretch σ ν (pushed t Φ)) =
    (1+σ)*⟪asField h,D t (J (pull t v))⟫_ℝ +
      ν*(Real.exp t^2*⟪asField h.r.r,D t (pull t v)⟫_ℝ +
        Real.exp (-t)^2*⟪asField h.y.y,D t (pull t v)⟫_ℝ) := by
  let w := D t (J (pull (-t) (asField h))) + asField (h.gen_nice.push t)
  have e : w + asField ((h.push t).st σ ν) =
      (1+σ) • J (asField (h.push t)) + ν •
        (Real.exp t^2 • asField (h.r.r.push t) + Real.exp (-t)^2 • asField (h.y.y.push t)) := by
    let a := asField (h.push t)
    let r := asField (h.r.r.push t)
    let y := asField (h.y.y.push t)
    let z := Real.exp t^2 • r + Real.exp (-t)^2 • y
    apply Lp.ext
    filter_upwards [Lp.coeFn_add w (asField ((h.push t).st σ ν)),h.time_ae t,
      asField_ae ((h.push t).st σ ν),Lp.coeFn_add ((1+σ) • J a) (ν • z),
      Lp.coeFn_smul (1+σ) (J a),Lp.coeFn_smul ν z,liftV_ae Jv a,asField_ae (h.push t),
      Lp.coeFn_add (Real.exp t^2 • r) (Real.exp (-t)^2 • y),
      Lp.coeFn_smul (Real.exp t^2) r,Lp.coeFn_smul (Real.exp (-t)^2) y,
      asField_ae (h.r.r.push t),asField_ae (h.y.y.push t)] with x i j l m n o b c d f g u q
    dsimp only [a,r,y,z,w,J] at *
    simp only [i,j,l,m,n,o,b,c,d,f,g,u,q,Pi.add_apply,Pi.smul_apply]
    exact h.total_stretch σ ν t x
  rw [pair_eq ((h.push t).st _ _),← inner_add_left,e,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,J_adj,
    h.push_pair,h.r.r.push_pair,h.y.y.push_pair]
  rw [J,liftV_pull]

theorem Nice.tension_ip (h : Nice Φ) (hs : 0 < S) (σ t : ℝ) (v : Field) :
    pair v (tension S σ (pushed t Φ)) =
      -(Real.exp (-t))*⟪asField h.y,D t ((background S).atTime t (pull t v))⟫_ℝ +
      σ*⟪asField h,D t (H ((gradient hs).atTime t (pull t v)))⟫_ℝ := by
  let w := pull t v
  let F := (background S).atTime t w
  let G := (gradient hs).atTime t w
  let a := asField ((h.push t).te S σ)
  have r : ⟪pull t a,w⟫_ℝ =
      ⟪asField h.y,-Real.exp (-t) • D t F⟫_ℝ + ⟪asField h,σ • D t (H G)⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,
      ← integral_add (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (asField h.y) _)
        (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (asField h) _)]
    apply integral_congr_ae
    filter_upwards [pull_ae t a,(sweep_pres t).quasiMeasurePreserving.ae
        (asField_ae ((h.push t).te S σ)),asField_ae h.y,asField_ae h,
      Lp.coeFn_smul (-Real.exp (-t)) (D t F),Lp.coeFn_smul σ (D t (H G)),
      liftV_ae (Dv t) F,liftV_ae (Dv t) (H G),liftV_ae Hv G,
      (background S).atTime_ae t w,(gradient hs).atTime_ae t w]
        with x i j l m n o b c d f g
    have e : sweep (-t) (sweep t x) = x := by simpa only [neg_neg] using sweep_inv (-t) x
    dsimp only [a,D,H,F,G] at *
    simp only [i,j,l,m,n,o,b,c,d,f,g,Pi.smul_apply,tension,h.push_y,pushed,e,Dv_eq]
    simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,PiLp.add_apply,
      PiLp.smul_apply,smul_eq_mul]
    have L (u : Vec) : Hv u = !₂[0,u 0] := rfl
    simp [L,background,gradient,bg,gradB,sweep_eq]
    ring
  rw [pair_eq ((h.push t).te S σ),← pull_ip t,r,real_inner_smul_right,real_inner_smul_right]

theorem moving_real {v a : ℝ → Field} {d : Field} {z : ℝ}
    (c : ContinuousOn v (Ici 0)) (ht : 0 < t) (hd : HasDerivAt a d t)
    (e : HasDerivAt (fun s => ⟪a t,v s⟫_ℝ) z t) :
    HasDerivAt (fun s => ⟪a s,v s⟫_ℝ) (⟪d,v t⟫_ℝ+z) t := by
  rw [hasDerivAt_iff_tendsto_slope] at e ⊢
  have q := (hd.tendsto_slope.inner (𝕜 := ℝ)
    ((c.continuousAt (Ici_mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds)).add e
  refine q.congr fun s => ?_
  simp only [slope_def_module,real_inner_smul_left,inner_sub_left,smul_eq_mul]; ring

def weakRate (hs : 0 < S) (σ ν t : ℝ) (v w : Field) (p : Nice Φ) :=
  (1+σ)*⟪asField p,D t (J v)⟫_ℝ +
    ν*(Real.exp t^2*⟪asField p.r.r,D t v⟫_ℝ +
      Real.exp (-t)^2*⟪asField p.y.y,D t v⟫_ℝ) +
    (-(Real.exp (-t))*⟪asField p.y,D t ((background S).atTime t w)⟫_ℝ +
      (-σ)*⟪asField p,D t (H ((gradient hs).atTime t w))⟫_ℝ)

def Weak (hs : 0 < S) (σ ν : ℝ) (v w : ℝ → Field) : Prop :=
  ∀ {Φ}, ∀ p : Nice Φ, divTest Φ → ∀ t > 0,
    HasDerivAt (fun s => ⟪asField p,D s (v s)⟫_ℝ) (weakRate hs σ ν t (v t) (w t) p) t

def carried (v : ℝ → Field) (s : ℝ) := pull s (v s)

theorem weak_of_fixed (hs : 0 < S) {σ ν : ℝ} {v w : ℝ → Field}
    (c : ContinuousOn v (Ici 0))
    (d : ∀ {Φ}, Nice Φ → divTest Φ → ∀ t ≥ 0, HasDerivWithinAt (fun s => pair (v s) Φ)
      (pair (v t) (stretch σ ν Φ) + pair (w t) (tension S (-σ) Φ)) (Ici 0) t) :
    Weak hs σ ν (carried v) (carried w) := by
  intro Φ p h t ht
  have e := (d (p.push t) (p.push_div h t) t ht.le).hasDerivAt (Ici_mem_nhds ht)
  simp_rw [pair_eq (p.push t)] at e
  have a := moving_real c ht (p.push_deriv t) e
  simp_rw [p.push_pair] at a
  rw [← add_assoc,p.stretch_ip,p.tension_ip hs] at a
  exact a

end Stagnation.Cartesian
