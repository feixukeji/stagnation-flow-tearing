import Stagnation.Early2.Stress

/-! After multiplication by b the momentum equation has constant leading
term β/t. The three clock factors cancel exactly. -/
open Set Filter Topology Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Early2
variable {P S K k t u b ε M : ℝ} {x : Tear}

theorem elliptic_bound {v g : H10} (i : 0 ≤ b) :
    ‖⟪v,elliptic H10 b g⟫_ℂ‖ ≤ ‖dx H10 v‖*‖dx H10 g‖ +
      b*‖val H10 v‖*‖val H10 g‖ := by
  rw [elliptic_form]
  refine (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg i,mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) i

theorem Scale.ell_bound (h : Scale S K t k) (f : Flat k (clock u) M ε x)
    (v : H10) {d A B : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (a : d*‖dx H10 v‖ ≤ A) (b : d*‖val H10 v‖ ≤ B) :
    d*k*‖⟪v,elliptic H10 (c S K (clock u)) x.2⟫_ℂ‖ ≤ (A+B)*ε := by
  have p := h.k0
  have e := f.eps.1
  have c0 := (c_pos h.S0 h.K0 (clock u)).le
  refine (mul_le_mul_of_nonneg_left (elliptic_bound c0)
    (mul_nonneg hd p.le)).trans ?_
  have r := mul_le_mul a f.vel (by positivity) ha
  have g := mul_le_mul b f.gmass (by positivity) hb
  have i := (h.c_le (clock u)).trans (show k^2 ≤ k by nlinarith [h.k1])
  linarith only [r,g,mul_le_mul_of_nonneg_right i
    (by positivity : 0 ≤ d*k*‖val H10 v‖*‖val H10 x.2‖)]

theorem Scale.probe_bounds (h : Scale S K t k) (hu : u ∈ Icc 0 t)
    (f : Flat k (clock u) M ε x) :
    k^2*‖lapPair S K u (testD h.k0) x.2‖ ≤ 12*Real.exp 2*ε ∧
    t*k^2*‖lapPair S K u (probeL h.k0 (c S K (clock u))) x.2‖ ≤ 60*Real.exp 2*ε := by
  obtain ⟨a,b,c,d⟩ := probe_size h.k0 h.k1
  have p := h.k0
  have e := f.eps.1
  have t0 := h.t0
  have g := h.ell_bound f _ p.le (by norm_num) (by norm_num) b a
  have j := h.ell_bound f _ (show 0 ≤ k^5 by positivity) (by norm_num) (by norm_num) d c
  have r : Real.exp (2*u) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr (by linarith [(h.upper hu).2])
  have w := mul_le_mul r g (by positivity) (Real.exp_pos _).le
  have z := mul_le_mul r j (by positivity) (Real.exp_pos _).le
  have l : k^2*‖lapPair S K u (testD h.k0) x.2‖ ≤ 12*Real.exp 2*ε := by
    rw [lapPair,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith only [w]
  refine ⟨l,?_⟩
  have y : k^6*‖lapPair S K u (testDD h.k0) x.2‖ ≤ 48*Real.exp 2*ε := by
    rw [lapPair,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith only [z]
  let q := Comoving.c S K (clock u)
  have cp : 0 < q := c_pos h.S0 h.K0 _
  have q1 : q ≤ 1 := (h.c_le _).trans h.ksq.2
  have a1 : lapPair S K u (probeL h.k0 q) x.2 =
      q*lapPair S K u (testD h.k0) x.2 - lapPair S K u (testDD h.k0) x.2 := by
    rw [probeL,lapPair,lapPair,lapPair,inner_sub_left,inner_smul_left,Complex.conj_ofReal]
    ring
  rw [a1]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ t*k^2)).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg cp.le]
  have i := mul_le_mul_of_nonneg_right (mul_le_one₀ h.time_le cp.le q1)
    (show 0 ≤ k^2*‖lapPair S K u (testD h.k0) x.2‖ by positivity)
  have m := mul_le_mul_of_nonneg_right h.visc
    (show 0 ≤ k^2*‖lapPair S K u (testDD h.k0) x.2‖ by positivity)
  linarith only [i,m,l,y]

def momentumError (P M : ℝ) :=
  60*P*Real.exp 2^2 + Real.exp 2*forceError M + β*traceBound

theorem Scale.force_rate (h : Scale S K t k) (hu : u ∈ Icc 0 t)
    (f : Flat k (clock u) M ε x)
    (tr : ‖trace x.1-1‖ ≤ traceBound*ε) :
    ‖-(Wave.K K u:ℂ)*Real.exp (2*u)*⟪testD h.k0,force Wave.Even H10 S K (clock u) x.1⟫_ℂ -
      (K:ℂ)*β‖ ≤ K*((Real.exp 2*forceError M + β*traceBound)*ε) := by
  let Z := ⟪testD h.k0,force Wave.Even H10 S K (clock u) x.1⟫_ℂ
  let D := Wave.K K u * Real.exp (2*u)
  have l : D * r (clock u) = K := by
    unfold D Wave.K r
    rw [time_clock hu.1,mul_assoc K,mul_assoc K,← Real.exp_add,← Real.exp_add]
    ring_nf; simp
  have j : -(Wave.K K u:ℂ)*Real.exp (2*u)*Z - (K:ℂ)*β =
      -(D:ℂ)*(Z+β*r (clock u)*trace x.1) + K*β*(trace x.1-1) := by
    have le : (D:ℂ)*r (clock u) = K := by exact_mod_cast l
    have de : (Wave.K K u:ℂ)*Real.exp (2*u) = D := (Complex.ofReal_mul _ _).symm
    rw [neg_mul,de]
    linear_combination ((β:ℂ)*trace x.1)*le
  rw [j]
  refine (norm_add_le _ _).trans ?_
  have kp := h.K0
  have bp := β_pos
  have dp : 0 < D := by unfold D Wave.K; positivity
  have dc : D ≤ K*Real.exp 2 := by
    unfold D Wave.K
    exact mul_le_mul (mul_le_of_le_one_right kp.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)))
      (Real.exp_le_exp.mpr (by linarith [(h.upper hu).2])) (Real.exp_pos _).le kp.le
  rw [norm_mul,norm_neg,norm_mul ((K:ℂ)*β),norm_mul (K:ℂ),Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg dp.le,Real.norm_of_nonneg kp.le,Real.norm_of_nonneg bp.le]
  have g := mul_le_mul dc (probe_force h hu f) (norm_nonneg _) (by positivity)
  unfold Z
  linarith only [g,mul_le_mul_of_nonneg_left tr (mul_pos kp bp).le]

theorem Scale.vort_bound (h : Scale S K t k) (hp : 0 ≤ P) (hu : u ∈ Icc 0 t)
    (f : Flat k (clock u) M ε x)
    (tr : ‖trace x.1-1‖ ≤ traceBound*ε) :
    t*‖((k^2:ℝ):ℂ)*(vortRate P S K u x (testD h.k0) (probeL h.k0 (c S K (clock u))) -
      (K:ℂ)*β)‖ ≤ momentumError P M * ε := by
  let ψ := probeL h.k0 (c S K (clock u))
  let F := -(Wave.K K u:ℂ)*Real.exp (2*u)*⟪testD h.k0,force Wave.Even H10 S K (clock u) x.1⟫_ℂ
  have a : vortRate P S K u x (testD h.k0) ψ - (K:ℂ)*β =
      -(P:ℂ)*Real.exp (2*u)*lapPair S K u ψ x.2 + (F-(K:ℂ)*β) := by
    unfold vortRate F; ring
  have p := h.k0
  have d := h.t0
  rw [a,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ t*k^2)).trans ?_
  rw [norm_mul,norm_mul (-(P:ℂ)),norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp,Real.norm_of_nonneg (Real.exp_pos _).le]
  have s := (h.probe_bounds hu f).2
  have r := mul_le_mul (show Real.exp (2*u) ≤ Real.exp 2 from
    Real.exp_le_exp.mpr (by linarith [(h.upper hu).2])) s (by positivity) (Real.exp_pos _).le
  have g := mul_le_mul_of_nonneg_left (h.force_rate hu f tr) (show 0 ≤ t*k^2 by positivity)
  have z := congrArg (fun y => y*((Real.exp 2*forceError M + β*traceBound)*ε)) h.phase
  unfold momentumError ψ F
  linarith only [g,z,mul_le_mul_of_nonneg_left r hp]

end Stagnation.Early2
