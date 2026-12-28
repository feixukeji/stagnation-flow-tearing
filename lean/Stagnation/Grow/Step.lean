import Stagnation.Grow.Entry

/-! A local estimate that may be concatenated. C and the alignment
delay D do not depend on the maximum length L of a step. -/
open Set Filter Topology Tearing Stagnation.Comoving
noncomputable section
namespace Stagnation.Grow

structure Step (C a b X Y Z : ℝ) (active : Prop) : Prop where
  upper : Y ≤ Real.exp (C+b)*X
  lower : active → Real.exp (a-C)*X ≤ -Z ∧ Y ≤ Real.exp (2*C)*(-Z)

variable {P S K k d t C a b X Y Z H : ℝ} {active : Prop}

theorem step_of_atten {f : ℝ} (hf : f = Real.exp (-a))
    (hu : f*Y ≤ Real.exp C * X)
    (hl : active → X ≤ Real.exp C * (f*(-Z))) :
    Step C a a X Y Z active := by
  have p : 0 < f := hf.symm ▸ Real.exp_pos _
  refine ⟨?_,fun h => ⟨?_,?_⟩⟩
  · apply le_of_mul_le_mul_left _ p
    rw [← mul_assoc f, hf,← Real.exp_add,show -a+(C+a) = C by ring]
    rwa [hf] at hu
  · have v := mul_le_mul_of_nonneg_left (hl h) (Real.exp_pos (a-C)).le
    rwa [← mul_assoc,← Real.exp_add,sub_add_cancel,← mul_assoc,hf,← Real.exp_add,add_neg_cancel,
      Real.exp_zero,one_mul] at v
  apply le_of_mul_le_mul_left _ p
  refine hu.trans ((mul_le_mul_of_nonneg_left (hl h) (Real.exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← Real.exp_add,two_mul,mul_left_comm]

theorem Step.widen {C' a' b' : ℝ} {v : Prop} (h : Step C a b X Y Z active)
    (hx : 0 ≤ X) (hc : C ≤ C') (l : a' ≤ a) (r : b ≤ b') (e : v → active) :
    Step C' a' b' X Y Z v := by
  refine ⟨h.upper.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hx),
    fun p => ?_⟩
  obtain ⟨u,w⟩ := h.lower (e p)
  have n := (mul_nonneg (Real.exp_pos _).le hx).trans u
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hx).trans u,
    w.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) n)⟩

def stepPrice (B H : ℝ) := Real.log (8*B*H^2)
theorem stepPrice_nn {B : ℝ} (hb : 1 ≤ B) (h : 1 ≤ H) : 0 ≤ stepPrice B H :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hb) (one_le_pow₀ h))

private theorem close_reset {B c f M E' z : ℝ} (hb : 1 ≤ B) (h : 1 ≤ H) (hp : 0 < f)
    (hx : 0 ≤ X) (hm : 0 ≤ M) (hc : c ≤ 1) (cp : 0 < c)
    (p : f*M ≤ 2*H^2*X) (u : Y ≤ B*M)
    (v : c*Z ≤ E' + tolerance H*M)
    (l : active → X ≤ 4*H^2*(f*(-E'))) (e : f = Real.exp (-z)) :
    Step (stepPrice B H) z z X Y Z active := by
  have bp := one_pos.trans_le hb
  have h0 := one_pos.trans_le h
  apply step_of_atten e
  · rw [stepPrice,Real.exp_log (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left p bp.le,mul_le_mul_of_nonneg_left u hp.le,
      show 0 ≤ B*H^2*X by positivity]
  intro a
  have s : X ≤ 8*H^2*(f*(-(c*Z))) := by
    have r : 8*H^2*(tolerance H*(2*H^2*X)) = X := by
      unfold tolerance; field_simp; ring
    have t := (tol_bounds h).1
    linarith only [r,l a,mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ H^2*f),
      mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ H^2*tolerance H)]
  have nz : 0 ≤ -Z := by
    by_contra! g
    have w := mul_neg_of_pos_of_neg cp g
    linarith only [s,hx,mul_neg_of_pos_of_neg (by positivity : 0 < H^2*f) w]
  rw [stepPrice,Real.exp_log (by positivity)]
  linarith only [s,mul_le_mul_of_nonneg_right (hc.trans hb)
    (show 0 ≤ H^2*f*(-Z) by positivity)]

theorem local_step (hp : 0 ≤ P) {b : ℝ} (hb : 0 < b) :
    ∃ C ≥ 0, ∃ D ≥ 1, ∀ L > 0, ∀ ε > 0,
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ S > 0, ∀ K > 0, β*K = 1/d^3 → ∀ k ∈ Ioc (0:ℝ) 1,
        k = All.sheet S K → k/√d ≤ b →
        ∃ l ∈ Ioc 0 (2:ℝ), |l-root P (J*(k/√d)^2)| ≤ ε ∧
        ∀ t ∈ Icc 0 (L*d^2), ∀ d' ∈ Icc d (2*d), ∀ x : Block, ∀ y : ℝ → Block,
          Continuous y → Differential Wave.Even H10 P S K x y →
          let z := reset t (vec (y t))
          let p := 2*(l/d^2)*t
          Step C p p (N k d (vec x)) (N (k*r t) d' z) (E (k*r t) z)
            (D*d^2 ≤ t ∧ Entry k (vec x)) := by
  obtain ⟨A,hA,c,hc,a,ha,f⟩ := directions hp hb
  obtain ⟨H,hH,g⟩ := uniform_split hA hc
  obtain ⟨B,hB,w⟩ := reset_bounds
  obtain ⟨u,hu,h1,h2⟩ := tol_bounds hH
  have h := one_pos.trans_le hH
  have p : 0 < factor H := by unfold factor; positivity
  let D := max 1 (-Real.log (tolerance H) / (2*a))
  have hD : 1 ≤ D := le_max_left _ _
  have dp := one_pos.trans_le hD
  refine ⟨stepPrice B H,stepPrice_nn hB hH,D,hD,fun L hL ε he => ?_⟩
  let η := tolerance H / (factor H*L)
  have v : 0 < η := by unfold η; positivity
  filter_upwards [f ε he,w u (hu.trans (by norm_num)) hL,
    residual_small hp hL v,Ioc_mem_nhdsGT one_pos] with d law change small hd
  intro S hs K hK e k hk sk q
  obtain ⟨l,hl,err,R,dir⟩ := law k hk.1 q
  have lp := ha.trans_le hl.1
  obtain ⟨spl,entry⟩ := g hk hd dir
  have d0 := hd.1
  refine ⟨l,⟨lp,hl.2⟩,err,?_⟩
  intro t ht d' hd' x y cy sol
  have b := material_forced hs hK k d sol cy
  have r0 : 0 < η/d^2 := by positivity
  have m : factor H*(η/d^2)*t ≤ tolerance H := by
    refine (mul_le_mul_of_nonneg_left ht.2 (mul_pos p r0).le).trans_eq ?_
    unfold η; field_simp
  have l0 : 0 ≤ l/d^2 := by positivity
  obtain ⟨i,j⟩ := compare_slab b hp hk.1 spl dir.graph l0 r0 ht.1 m
    (fun s h => small hk hK sk e s ⟨h.1,h.2.trans ht.2⟩ (y s))
  dsimp only at i j ⊢
  rw [sol.1] at i j
  obtain ⟨a1,a2⟩ := change t ht d' hd' k (vec (y t))
  refine close_reset hB hH (atten_pos _ _) (N_nn _ d0 _) (N_nn _ d0 _)
    (r_le _) (r_pos _) i a1 a2 (fun hx => j (entry _ hx.2) ?_) ?_
  · rw [atten,← Real.le_log_iff_exp_le u]
    have eq := (div_le_iff₀ (by positivity : 0 < 2*a)).mp
      (show -Real.log (tolerance H)/(2*a) ≤ D from le_max_right _ _)
    have z := mul_le_mul_of_nonneg_left hx.1 l0
    rw [show l/d^2*(D*d^2) = l*D by field_simp] at z
    linarith only [eq,z,mul_le_mul_of_nonneg_right hl.1 dp.le]
  rw [atten]; congr 1; ring

end Stagnation.Grow
