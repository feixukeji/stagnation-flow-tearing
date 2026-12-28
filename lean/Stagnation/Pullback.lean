import Stagnation.TimeTests

/-! Pullback of full-line test functions, including the transverse
Jacobian. A complex conjugate compensates for the Hilbert pairing. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Wave

def pull (n : ℕ) (φ : ℝ → ℂ) (t x : ℝ) :=
  (Real.exp (-t):ℂ)^n * conj (φ (Real.exp (-t)*x))

variable {φ : ℝ → ℂ}

theorem pull_cont (h : Good φ) (n : ℕ) : Continuous (Function.uncurry (pull n φ)) := by
  change Continuous (fun p : ℝ × ℝ =>
    (Real.exp (-p.1):ℂ)^n * conj (φ (Real.exp (-p.1)*p.2)))
  have := h.1.continuous; fun_prop

theorem pull_support (h : Good φ) (n : ℕ) (t : ℝ) :
    ∃ R > 0, ∀ s ∈ Icc (t-1) (t+1), ∀ x, R ≤ |x| → pull n φ s x = 0 := by
  obtain ⟨r,hr,e⟩ := Line.bounded_support h.2
  refine ⟨r/Real.exp (-(t+1)),by positivity,fun s hs x hx => ?_⟩
  have l : r ≤ |Real.exp (-s)*x| := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
    exact ((div_le_iff₀ (Real.exp_pos _)).mp hx).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hs.2)) (abs_nonneg _))
  simp [pull,e _ l]

theorem pull_good (h : Good φ) (n : ℕ) (t : ℝ) : Good (pull n φ t) := by
  constructor
  · exact contDiff_const.mul (Complex.conjCLE.contDiff.comp
      (h.1.comp (contDiff_const.mul contDiff_id)))
  obtain ⟨R,hR,e⟩ := pull_support h n t
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
  intro x hx
  exact abs_le.mp (le_of_not_gt fun k => hx (e t (by constructor <;> linarith) x k.le))

theorem conj_deriv {f : ℝ → ℂ} {x : ℝ} {y : ℂ} (d : HasDerivAt f y x) :
    HasDerivAt (fun t => conj (f t)) (conj y) x :=
  (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f x)).comp_hasDerivAt x d

theorem pull_der (h : Good φ) (n : ℕ) (t : ℝ) :
    deriv (pull n φ t) = pull (n+1) (deriv φ) t := by
  funext x
  have a := (h.der (Real.exp (-t)*x)).scomp x ((hasDerivAt_id' x).const_mul (Real.exp (-t)))
  refine ((conj_deriv a).const_mul ((Real.exp (-t):ℂ)^n)).deriv.trans ?_
  simp only [pull,Complex.real_smul,map_mul,Complex.conj_ofReal,pow_succ]
  ring

theorem pull_dt (h : Good φ) (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => pull n φ s x) (pull n (gen n φ) t x) t := by
  have d := (hasDerivAt_id' t).fun_neg.exp
  have a := (h.der (Real.exp (-t)*x)).scomp t (d.mul_const x)
  refine ((d.ofReal_comp.pow n).fun_mul (conj_deriv a)).congr_deriv ?_
  simp only [pull,gen,Complex.real_smul,map_mul,map_neg,map_add,map_natCast,Complex.conj_ofReal,
    Pi.pow_apply]
  push_cast
  cases n with
  | zero => norm_num
  | succ n => simp only [Function.comp_apply,Nat.succ_sub_one,pow_succ]; push_cast; ring

theorem pull_L2_deriv (h : Good φ) (n : ℕ) {u v : ℝ → LLn}
    (a : ∀ t, (u t : ℝ → ℂ) =ᵐ[volume] pull n φ t)
    (b : ∀ t, (v t : ℝ → ℂ) =ᵐ[volume] pull n (gen n φ) t) (t : ℝ) :
    HasDerivAt u (v t) t := by
  obtain ⟨r,p,e⟩ := pull_support h n t
  obtain ⟨s,q,f⟩ := pull_support (h.gen_good n) n t
  exact derivative_L2 a b (pull_cont h _) (pull_cont (h.gen_good _) _) (pull_dt h n) t
    (lt_max_of_lt_left p : 0 < max r s)
    (fun w hw x hx => ⟨e _ hw x ((le_max_left _ _).trans hx),
      f _ hw x ((le_max_right _ _).trans hx)⟩)

/-- H¹ representation of the transported test with one Jacobian. -/
def probe (h : Good φ) (t : ℝ) : H1R :=
  (Line.test_lift (pull_good h 1 t).1 (pull_good h 1 t).2).choose

theorem probe_val (h : Good φ) (t : ℝ) :
    (H1R.toL (probe h t) : ℝ → ℂ) =ᵐ[volume] pull 1 φ t :=
  (Line.test_lift (pull_good h 1 t).1 (pull_good h 1 t).2).choose_spec.1

theorem probe_dx (h : Good φ) (t : ℝ) :
    (H1R.d (probe h t) : ℝ → ℂ) =ᵐ[volume] pull 2 (deriv φ) t := by
  rw [← show deriv (pull 1 φ t) = pull 2 (deriv φ) t from pull_der h _ _]
  exact (Line.test_lift (pull_good h 1 t).1 (pull_good h 1 t).2).choose_spec.2

theorem derivative_pair {f : ℝ → H1R} {v : H1R} {t : ℝ}
    (a : HasDerivAt (fun t => H1R.toL (f t)) (H1R.toL v) t)
    (b : HasDerivAt (fun t => H1R.d (f t)) (H1R.d v) t) :
    HasDerivAt f v t := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero] at a b ⊢
  have h := ((a.pow 2).add (b.pow 2)).sqrt
  norm_num at h
  refine h.congr fun s => ?_
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),H1R.norm_sq]
  simp only [slope_def_module,map_sub,ContinuousLinearMap.map_smul_of_tower]

theorem probe_deriv (h : Good φ) (t : ℝ) :
    HasDerivAt (probe h) (probe h.adv t) t := by
  apply derivative_pair
  · refine pull_L2_deriv (u := fun s => H1R.toL (probe h s))
      (v := fun s => H1R.toL (probe h.adv s)) h 1 (probe_val h) ?_ t
    intro s
    rw [show gen 1 φ = transport φ by funext x; simp [gen,transport]]
    exact probe_val h.adv s
  refine pull_L2_deriv (u := fun s => H1R.d (probe h s))
    (v := fun s => H1R.d (probe h.adv s)) h.dd 2 (probe_dx h) ?_ t
  intro s
  rw [← h.adv_der]
  exact probe_dx h.adv s

end Stagnation.Wave
