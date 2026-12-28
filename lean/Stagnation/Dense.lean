import Stagnation.Totality

/-! Density of compact smooth spatial tests and of their images by the
reference Laplacian, both in H¹. -/
open Set MeasureTheory Filter Topology Tearing
open scoped InnerProductSpace ComplexConjugate ContDiff
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

variable {φ ψ : ℝ → ℂ}

theorem probe_zero (h : Good φ) :
    (H1R.toL (probe h 0) : ℝ → ℂ) =ᵐ[volume] fun x => conj (φ x) := by
  filter_upwards [probe_val h 0] with x hx
  simpa [pull] using hx

theorem ref_eq (p : Good φ) (u : H1R) :
    ⟪probe p 0,u⟫_ℂ = ip0 (probe (p.lap 1) 0) u := by
  have h := physicalLap_probe 1 1 p (le_refl 0) u
  have c0 : c 1 1 (clock 0) = 1 := by simp [c,clock,r,time,δ]
  have k0 : κ 1 1 0 = 1 := by simp [κ,K,δ]
  simp only [physicalLap,c0,k0,scaledIP,Real.exp_zero,mul_zero,Complex.ofReal_one,one_mul] at h
  rw [← h,add_comm]
  rfl

theorem ref_split (p : Good φ) :
    mass Even (ev (probe (p.lap 1) 0)) = ev (probe p 0) ∧
    mass H10 (od (probe (p.lap 1) 0)) = od (probe p 0) := by
  have e : ∀ u, ip0 u (probe (p.lap 1) 0) = scaledIP 1 u (probe p 0) := by
    intro u
    have z := congrArg (starRingEnd ℂ) (ref_eq p u)
    simp only [ip0,inner_conj_symm] at z
    rw [ip0,← z,scaledIP,Complex.ofReal_one,one_mul,add_comm (ip1 _ _)]
    rfl
  have a : ∀ (X : Submodule ℂ H1) [CompleteSpace X] (v : X), elliptic X 1 v = v := by
    intro X i v
    apply ext_inner_left ℂ
    intro w; rw [ell_decomp]; simp
  simpa only [a] using weak_ell_split e

def Good.sum (p : Good φ) (q : Good ψ) : Good (φ+ψ) :=
  ⟨p.1.add q.1,p.2.add q.2⟩

def constTest (z : ℂ) (φ : ℝ → ℂ) (x : ℝ) := conj z * φ x

theorem Good.mul (p : Good φ) (z : ℂ) : Good (constTest z φ) :=
  ⟨contDiff_const.mul p.1,p.2.mul_left (f := fun _ => conj z)⟩

theorem lap_sum (p : Good φ) (q : Good ψ) : L 1 (φ+ψ) = L 1 φ + L 1 ψ := by
  have w : ∀ {a b : ℝ → ℂ}, Good a → Good b → deriv (a+b) = deriv a + deriv b :=
    fun f g => funext fun x => ((f.der x).add (g.der x)).deriv
  funext x
  simp only [L,w p q,w p.dd q.dd,Pi.add_apply]; ring

theorem lap_scalar (p : Good φ) (z : ℂ) : L 1 (constTest z φ) = constTest z (L 1 φ) := by
  have w : ∀ {a : ℝ → ℂ}, Good a → deriv (constTest z a) = constTest z (deriv a) :=
    fun f => funext fun x => ((f.der x).const_mul _).deriv
  funext x
  simp only [L,w p,w p.dd]
  unfold constTest L; ring

def testSet (j : Bool) : Set H1R :=
  {u | ∃ φ : ℝ → ℂ, ∃ p : Good φ, u = if j then probe (p.lap 1) 0 else probe p 0}

theorem test_sum {j : Bool} {u v : H1R} (a : u ∈ testSet j) (b : v ∈ testSet j) :
    u+v ∈ testSet j := by
  obtain ⟨φ,p,rfl⟩ := a
  obtain ⟨ψ,q,rfl⟩ := b
  refine ⟨φ+ψ,p.sum q,?_⟩
  have e : ∀ {f g h : ℝ → ℂ}, ∀ (hf : Good f) (hg : Good g) (hh : Good h), h=f+g →
      probe hf 0 + probe hg 0 = probe hh 0 := by
    intro f g h hf hg hh m
    apply H1R.toL_injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [probe_zero hf,probe_zero hg,probe_zero hh,
      Lp.coeFn_add (H1R.toL (probe hf 0)) (H1R.toL (probe hg 0))] with x i k l r
    rw [r,Pi.add_apply,i,k,l,m,Pi.add_apply,map_add]
  split_ifs
  · exact e _ _ _ (lap_sum p q)
  exact e _ _ _ rfl

theorem test_smul {j : Bool} {u : H1R} (a : u ∈ testSet j) (z : ℂ) : z • u ∈ testSet j := by
  obtain ⟨φ,p,rfl⟩ := a
  refine ⟨_,p.mul z,?_⟩
  have e : ∀ {f g : ℝ → ℂ}, ∀ (hf : Good f) (hg : Good g), g = constTest z f →
      z • probe hf 0 = probe hg 0 := by
    intro f g hf hg m
    apply H1R.toL_injective
    rw [map_smul]
    apply Lp.ext
    filter_upwards [probe_zero hf,probe_zero hg,Lp.coeFn_smul z (H1R.toL (probe hf 0))]
      with x i k l
    rw [l,Pi.smul_apply,i,k,m,constTest,map_mul,starRingEnd_self_apply]; rfl
  split_ifs
  · exact e _ _ (lap_scalar p z)
  exact e _ _ rfl

def testSub (j : Bool) : Submodule ℂ H1R where
  carrier := testSet j
  add_mem' := test_sum
  smul_mem' := fun z _ h => test_smul h z
  zero_mem' := by
    have p : Good 0 := ⟨contDiff_const,HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)⟩
    have e : (if j then probe (p.lap 1) 0 else probe p 0) ∈ testSet j := ⟨_,p,rfl⟩
    simpa only [zero_smul] using test_smul e 0

def testPath (p : Good φ) (s : ℝ) := probe (p.shift s) 0

theorem testPath_dx (p : Good φ) (s : ℝ) : H1R.d (testPath p s) = phi p.dd s := by
  apply Lp.ext
  filter_upwards [probe_dx (p.shift s) 0,phi_ae p.dd s] with x a b
  rw [testPath,a,b,pull,tr_deriv p]; simp [tr]

theorem testPath_deriv (p : Good φ) (s : ℝ) :
    HasDerivAt (testPath p) (testPath p.dd s) s := by
  apply derivative_pair
  · exact phi_deriv p s
  simp_rw [testPath_dx]
  exact phi_deriv p.dd s

theorem testPath_norm (p : Good φ) (s : ℝ) : ‖testPath p s‖ = ‖testPath p 0‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [H1R.norm_sq,H1R.norm_sq,testPath_dx,testPath_dx,phi_norm p.dd s]
  exact congrArg (fun x => x^2 + ‖phi p.dd 0‖^2) (phi_norm p s)

theorem test_ode {v : H1R}
    (h : ∀ {φ : ℝ → ℂ} (p : Good φ), ⟪probe (p.lap 1) 0,v⟫_ℂ = 0) :
    ∀ {φ : ℝ → ℂ} (p : Good φ), ⟪probe p 0,v⟫_ℂ = 0 := by
  intro φ p
  let f := fun s => ⟪testPath p s,v⟫_ℂ
  let g := fun s => ⟪testPath p.dd s,v⟫_ℂ
  have q : ∀ {ψ : ℝ → ℂ} (a : Good ψ) (s : ℝ), ‖⟪testPath a s,v⟫_ℂ‖ ≤
      ‖testPath a 0‖*‖v‖ := fun a s => (norm_inner_le_norm _ _).trans_eq (by rw [testPath_norm])
  have k : ∀ s, ⟪testPath p.dd.dd s,v⟫_ℂ = f s := by
    intro s
    have eq : probe ((p.shift s).lap 1) 0 = testPath p s - testPath p.dd.dd s := by
      apply H1R.toL_injective
      rw [map_sub]
      apply Lp.ext
      filter_upwards [probe_zero ((p.shift s).lap 1), phi_ae p s, phi_ae p.dd.dd s,
        Lp.coeFn_sub (phi p s) (phi p.dd.dd s)] with x a b c d
      change H1R.toL _ x = (phi p s - phi p.dd.dd s : LLn) x
      rw [a,d,Pi.sub_apply,b,c,L,tr_deriv p,tr_deriv p.dd]
      simp [tr]
    have j := h (p.shift s)
    rw [eq,inner_sub_left] at j
    exact (sub_eq_zero.mp j).symm
  have d : ∀ s, HasDerivAt f (g s) s := by
    intro s
    exact ((testPath_deriv p s).inner ℂ (hasDerivAt_const s v)).congr_deriv (by simp [g])
  have e : ∀ s, HasDerivAt g (f s) s := by
    intro s
    exact ((testPath_deriv p.dd s).inner ℂ (hasDerivAt_const s v)).congr_deriv (by simp [k])
  have b : probe p 0 = testPath p 0 := by
    apply H1R.toL_injective
    apply Lp.ext
    filter_upwards [probe_zero p,probe_zero (p.shift 0)] with x a c
    rw [testPath,a,c]; simp [tr]
  rw [b]
  exact bounded_ode (q p) (q p.dd) d e

theorem dense_tests (j : Bool) : Dense (testSet j) := by
  have d : (testSub j)ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    have e : ∀ {φ : ℝ → ℂ} (p : Good φ),
        ⟪if j then probe (p.lap 1) 0 else probe p 0,v⟫_ℂ = 0 :=
      fun p => (Submodule.mem_orthogonal _ _).mp hv _ ⟨_,p,rfl⟩
    apply separates_zero
    cases j
    · exact lap_separates fun p => (ref_eq p v).symm.trans (e p)
    -- A second use of the bounded ODE argument, this time for the H¹ pairing.
    have a : ∀ {φ : ℝ → ℂ} (p : Good φ), ⟪probe (p.lap 1) 0,v⟫_ℂ = 0 :=
      fun p => e p
    apply lap_separates
    intro ψ p
    exact (ref_eq p v).symm.trans (test_ode a p)
  rw [dense_iff_closure_eq]
  have h := (Submodule.topologicalClosure_eq_top_iff (K := testSub j)).mpr d
  have e := congrArg (fun X : Submodule ℂ H1R => (X : Set H1R)) h
  exact e
end Stagnation.Wave
