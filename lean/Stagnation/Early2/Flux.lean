import Stagnation.Early2.Averages

/-! Persistence of unit trace on a quiet trial. -/
open Set Filter Topology Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Early2
variable {P S K t k u m ε M : ℝ} {x : Tear}

theorem variation {f g : ℝ → ℂ} {B : ℝ} (ht : 0 < t)
    (d : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (g s) (Ici 0) s)
    (b : ∀ s ∈ Icc 0 t, t*‖g s‖ ≤ B) (h : u ∈ Icc 0 t) :
    ‖f u - f 0‖ ≤ B := by
  have c : ContinuousOn f (Icc 0 t) := fun s hs =>
    (d s hs).continuousWithinAt.mono Icc_subset_Ici_self
  have p : 0 ≤ B := (mul_nonneg ht.le (norm_nonneg _)).trans (b 0 ⟨le_rfl,ht.le⟩)
  have l := norm_image_sub_le_of_norm_deriv_right_le_segment (C := B/t) c
    (fun s hs => (d s (Ico_subset_Icc_self hs)).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs => by rw [le_div_iff₀ ht,mul_comm]; exact b s (Ico_subset_Icc_self hs)) u h
  rw [sub_zero] at l
  exact l.trans ((mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ B/t)).trans_eq
    (div_mul_cancel₀ _ ht.ne'))

def testFlux (m : ℝ) : Wave.Even := ⟨E m,Submodule.mem_top⟩
def fluxBound := 65*Real.exp 2 + 32*β

theorem lap_mean (hm : 0 < m) (b : ℝ) (v : Wave.Even) :
    (m:ℂ)*⟪testFlux m,elliptic Wave.Even b v⟫_ℂ =
      -(m:ℂ)^2*(mean m (val Wave.Even v)-trace v) + (m:ℂ)*b*⟪e m,val Wave.Even v⟫_ℂ := by
  rw [elliptic_form]
  change (m:ℂ)*(⟪H1.d (E m),H1.d v⟫_ℂ + (b:ℂ)*⟪e m,H1.toL2 v⟫_ℂ) =
    -(m:ℂ)^2*(mean m (H1.toL2 v)-trace v) + (m:ℂ)*b*⟪e m,H1.toL2 v⟫_ℂ
  rw [E_dx hm,inner_smul_left,map_neg,Complex.conj_ofReal,mean_trace hm]
  ring

theorem flux_bound (h : Scale S K t k) (hu : u ∈ Icc 0 t)
    (f : Flat k (clock u) M ε x) (hm : m = (k^2)⁻¹) :
    t*‖(m:ℂ)*fluxRate S K u x (testFlux m)‖ ≤ fluxBound*ε := by
  have p := h.k0
  have ep := f.eps.1
  have c0 := c_pos h.S0 h.K0 (clock u)
  have b := β_pos
  have n : Narrow k m := hm.symm ▸ h.narrow
  have mp := n.mp
  have t0 := h.t0
  have l : t*‖(m:ℂ)*⟪testFlux m,elliptic Wave.Even (c S K (clock u)) x.1⟫_ℂ‖ ≤
      65*ε := by
    rw [lap_mean mp]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) t0.le).trans ?_
    simp only [norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg mp.le,
      Real.norm_of_nonneg c0.le]
    have a : t*m^2 ≤ 1 := by
      rw [hm,inv_pow,← div_eq_mul_inv,div_le_one (by positivity),← pow_mul]; exact h.visc
    have g : m*c S K (clock u) ≤ 1 := by
      rw [hm,inv_mul_le_iff₀ (by positivity),mul_one]; exact h.c_le _
    have u1 := mul_le_mul a (f.flux_average n) (norm_nonneg _) one_pos.le
    have u2 := mul_le_mul g ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_right n.norm (norm_nonneg (val Wave.Even x.1))))
      (norm_nonneg _) one_pos.le
    have u3 : t ≤ k := h.visc.trans (by
      simpa using pow_le_pow_of_le_one p.le h.k1 (show 1 ≤ 4 by decide))
    linarith only [u1,mul_le_mul u3 u2 (by positivity) p.le,f.amass]
  have d : (m:ℂ)*fluxRate S K u x (testFlux m) =
      -(Real.exp (2*u):ℂ)*((m:ℂ)*⟪testFlux m,elliptic Wave.Even (c S K (clock u)) x.1⟫_ℂ) +
      Wave.K K u * mean m (field (clock u) (val H10 x.2)) := by
    rw [fluxRate,lapPair,mean,show val Wave.Even (testFlux m) = Early2.e m from rfl]
    ring
  rw [d]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) t0.le).trans ?_
  have w := h.K0
  have r : 0 < Wave.K K u := mul_pos w (Real.exp_pos _)
  have r1 : Wave.K K u ≤ K :=
    mul_le_of_le_one_right w.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1))
  have r2 : Real.exp (2*u) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [(h.upper hu).2])
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_mul (Wave.K K u : ℂ),Complex.norm_real,Real.norm_of_nonneg r.le]
  have i := mul_le_mul r2 l (by positivity) (Real.exp_pos _).le
  have j := mul_le_mul_of_nonneg_left
    (mul_le_mul r1 (f.velocity_average n) (norm_nonneg _) w.le) t0.le
  unfold fluxBound
  linarith only [i,j,congrArg (fun z => β*ε*z) h.phase]

def traceBound := 128 + fluxBound

theorem trace_one (h : Scale S K t k) {y : ℝ → Tear}
    (dy : Differential Wave.Even H10 P S K (data k) y)
    (g : ∀ s ∈ Icc 0 t, Flat k (clock s) M ε (y (clock s))) (hu : u ∈ Icc 0 t) :
    ‖trace (y (clock u)).1-1‖ ≤ traceBound*ε := by
  let m := (k^2)⁻¹
  let v := fun s => mean m (val Wave.Even (y (clock s)).1)
  let w := fun s => (m:ℂ)*fluxRate S K s (y (clock s)) (testFlux m)
  have a : ∀ s ∈ Icc 0 t, HasDerivWithinAt v (w s) (Ici 0) s :=
    fun _ e => (physical_flux le_top h.S0 h.K0 dy (testFlux m) e.1).const_mul (m:ℂ)
  have i := variation h.t0 a (fun _ e => flux_bound h e (g _ e) rfl) hu
  have z := (g _ ⟨le_rfl,h.t0.le⟩).flux_average h.narrow
  have p : trace (y (clock 0)).1 = 1 := by
    rw [show clock 0 = 0 by simp [clock],dy.1]; exact E_zero h.k0
  rw [p] at z
  have q := (g _ hu).flux_average h.narrow
  change ‖v 0-1‖ ≤ _ at z
  change ‖v u-trace (y (clock u)).1‖ ≤ _ at q
  rw [norm_sub_rev] at q
  unfold traceBound
  have a1 := dist_triangle (trace (y (clock u)).1) (v u) 1
  have a2 := dist_triangle (v u) (v 0) 1
  simp only [dist_eq_norm] at a1 a2
  linarith only [z,q,i,a1,a2]

end Stagnation.Early2
