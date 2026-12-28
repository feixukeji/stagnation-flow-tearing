import Stagnation.Layer

/-! Attainment by the midpoint identity. Passing to a subsequence at
one Lebesgue point also recovers the trace of the limiting flux. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation.Layer

variable {P l : ℝ}

local instance : NeZero μp := ⟨by
  intro h
  have e := congrArg (fun m : Measure ℝ => m univ) h
  simp [μp] at e⟩

def avg (a b : L2) : L2 := (2:ℂ)⁻¹ • (a+b)
theorem avg_ae (a b : L2) : ∀ᵐ x ∂μp, avg a b x = (a x + b x)/2 := by
  filter_upwards [Lp.coeFn_smul (2:ℂ)⁻¹ (a+b), Lp.coeFn_add a b] with x h h'
  simp only [avg, h, Pi.smul_apply, h', Pi.add_apply, smul_eq_mul]
  ring

theorem avg_prim (a b : L2) (x : ℝ) : prim (avg a b) x = (prim a x + prim b x)/2 := by
  have e : (avg a b : ℝ → ℂ) =ᵐ[μp] fun t => (2:ℂ)⁻¹ * (a t + b t) := by
    filter_upwards [avg_ae a b] with x h; rw [h]; ring
  rw [prim_congr e, prim_smul, prim_add (L2.memLp a) (L2.memLp b)]; ring

def mid (U V : Layer P) : Layer P where
  p := (U.p + V.p) / 2
  g := avg U.g V.g
  w := avg U.w V.w
  q := avg U.q V.q
  r := avg U.r V.r
  flux := by
    filter_upwards [avg_ae U.w V.w, U.flux, V.flux] with x hx hu hv
    rw [hx, hu, hv, avg_prim, avg_prim]; ring
  visc := by
    intro hP
    obtain ⟨a, ha⟩ := U.visc hP
    obtain ⟨b, hb⟩ := V.visc hP
    refine ⟨(a+b)/2, ?_⟩
    filter_upwards [avg_ae U.q V.q, ha, hb] with x hx hu hv
    rw [hx, hu, hv, avg_prim]; ring
  invisc := by intro h; simp [avg, U.invisc h, V.invisc h]

theorem avg_sq (a b : L2) :
    4*‖avg a b‖^2 + ‖a-b‖^2 = 2*(‖a‖^2 + ‖b‖^2) := by
  simp only [avg, norm_smul, norm_inv, Complex.norm_ofNat]
  linarith [parallelogram_law_with_norm ℂ a b]

def gap (l : ℝ) (U V : Layer P) :=
  ‖U.g-V.g‖^2 + l*‖U.w-V.w‖^2 + l^2*‖U.q-V.q‖^2 + P*l*‖U.r-V.r‖^2

theorem identity (l : ℝ) (U V : Layer P) :
    4*cost l (mid U V) + gap l U V = 2*(cost l U + cost l V) := by
  simp only [cost, mid, gap, Complex.div_ofNat_re, Complex.add_re]
  linear_combination avg_sq U.g V.g + l * avg_sq U.w V.w +
    l^2 * avg_sq U.q V.q + P*l * avg_sq U.r V.r

theorem gap_le (hP : 0 ≤ P) (hl : 0 < l) (U V : Layer P) :
    gap l U V ≤ 2*(cost l U + cost l V) + 4*H P l := by
  linarith [identity l U V, H_ge hP hl (mid U V)]

theorem gap_bounds (hP : 0 ≤ P) (hl : 0 < l) (U V : Layer P) :
    ‖U.g-V.g‖^2 ≤ gap l U V ∧ l*‖U.w-V.w‖^2 ≤ gap l U V ∧
    l^2*‖U.q-V.q‖^2 ≤ gap l U V ∧ P*l*‖U.r-V.r‖^2 ≤ gap l U V := by
  unfold gap
  have := sq_nonneg ‖U.g - V.g‖
  have := show 0 ≤ l*‖U.w-V.w‖^2 by positivity
  have := show 0 ≤ l^2*‖U.q-V.q‖^2 by positivity
  have := show 0 ≤ P*l*‖U.r-V.r‖^2 by positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem unique (hP : 0 ≤ P) (hl : 0 < l) {U V : Layer P}
    (hu : cost l U = -H P l) (hv : cost l V = -H P l) : U = V := by
  obtain ⟨a,b,c,d⟩ := gap_bounds hP hl U V
  have z : gap l U V ≤ 0 := by linarith [gap_le hP hl U V]
  have zero : ∀ {x y : L2} {k : ℝ}, 0 < k → k*‖x-y‖^2 ≤ gap l U V → x = y := by
    intro x y k hk he
    by_contra h
    have := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    exact (not_lt_of_ge (he.trans z)) (by positivity)
  have eg := zero one_pos (by rw [one_mul]; exact a : 1*‖U.g-V.g‖^2 ≤ _)
  have ew := zero hl b
  have eq := zero (by positivity) c
  have er : U.r = V.r := by
    rcases hP.eq_or_lt with h|h
    · rw [U.invisc h.symm, V.invisc h.symm]
    exact zero (by positivity) d
  refine Layer.ext ?_ eg ew eq er
  have hu' := U.flux
  rw [eg,ew,eq] at hu'
  obtain ⟨x,hx,hx'⟩ := (hu'.and V.flux).exists
  exact add_right_cancel (add_right_cancel (sub_left_inj.mp (hx.symm.trans hx')))

theorem cauchy_coord {U : ℕ → Layer P} (hP : 0 ≤ P) (hl : 0 < l)
    (h : Tendsto (fun n => cost l (U n)) atTop (𝓝 (-H P l)))
    (f : Layer P → L2) {k : ℝ} (hk : 0 < k)
    (hf : ∀ A B, k*‖f A-f B‖^2 ≤ gap l A B) : CauchySeq fun n => f (U n) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds
    (show -H P l < -H P l + k*ε^2/4 from lt_add_of_pos_right _ (by positivity))))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  by_contra! h'
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h' 2) hk.le
  linarith [hh.trans ((hf _ _).trans (gap_le hP hl (U n) (U N))), hN n hn, hN N le_rfl]

theorem prim_limit {f : ℕ → L2} {g : L2} (hf : Tendsto f atTop (𝓝 g))
    {x : ℝ} (hx : 0 < x) : Tendsto (fun n => prim (f n) x) atTop (𝓝 (prim g x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => H1.prim_L2_sub_le _ _ hx.le) ?_
  simpa using hf.const_mul (√x)

/-- If fₙ = cₙ + bₙ, strong L² convergence of fₙ and pointwise
convergence of bₙ give the same representation in the limit. -/
theorem trace_limit {f : ℕ → L2} {g : L2} {c : ℕ → ℂ} {b : ℕ → ℝ → ℂ} {a : ℝ → ℂ}
    (hf : Tendsto f atTop (𝓝 g)) (hb : ∀ x > 0, Tendsto (fun n => b n x) atTop (𝓝 (a x)))
    (he : ∀ n, ∀ᵐ x ∂μp, f n x = c n + b n x) :
    ∃ p : ℂ, (∀ᵐ x ∂μp, g x = p + a x) ∧ ∃ σ : ℕ → ℕ,
      Tendsto σ atTop atTop ∧ Tendsto (fun n => c (σ n)) atTop (𝓝 p) := by
  obtain ⟨σ, hs, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hall := ht.and ((ae_all_iff.2 he).and ae_μp_pos)
  obtain ⟨x,hx,ex,hx0⟩ := hall.exists
  have hp : Tendsto (fun n => c (σ n)) atTop (𝓝 (g x - a x)) := by
    refine (hx.sub ((hb x hx0).comp hs.tendsto_atTop)).congr fun n => ?_
    simp only [Function.comp_apply, ex, add_sub_cancel_right]
  refine ⟨_, ?_, σ, hs.tendsto_atTop, hp⟩
  filter_upwards [hall] with y hy
  obtain ⟨ty,ey,hy⟩ := hy
  exact tendsto_nhds_unique ty ((hp.add ((hb y hy).comp hs.tendsto_atTop)).congr
    fun n => (ey (σ n)).symm)

theorem minimum (hP : 0 ≤ P) (hl : 0 < l) : ∃! U : Layer P, cost l U = -H P l := by
  obtain ⟨V,-⟩ := trial P hl
  obtain ⟨s,-,hs,hm⟩ := exists_seq_tendsto_sInf
    (show (range (cost (P := P) l)).Nonempty from ⟨_,mem_range_self V⟩)
    ⟨_,forall_mem_range.2 (lower hP hl)⟩
  choose U hU using hm
  have h : Tendsto (fun n => cost l (U n)) atTop (𝓝 (-H P l)) := by
    simpa only [H, neg_neg, hU] using hs.congr (fun n => (hU n).symm)
  have cc := cauchy_coord hP hl h
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (cc g one_pos
    (fun A B => by rw [one_mul]; exact (gap_bounds hP hl A B).1))
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (cc w hl
    (fun A B => (gap_bounds hP hl A B).2.1))
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete (cc q (show 0 < l^2 by positivity)
    (fun A B => (gap_bounds hP hl A B).2.2.1))
  have cr : CauchySeq (fun n => (U n).r) := by
    rcases hP.eq_or_lt with h0|h0
    · simp only [invisc _ h0.symm]; exact cauchySeq_const _
    exact cc r (mul_pos h0 hl) fun A B => (gap_bounds hP hl A B).2.2.2
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete cr
  have er : P = 0 → r = 0 := by
    intro h0
    simp only [invisc _ h0] at hr
    exact tendsto_nhds_unique hr tendsto_const_nhds
  have vr : P ≠ 0 → ∃ c : ℂ, ∀ᵐ x ∂μp, q x = c + prim r x := by
    intro h0
    choose c hc using fun n => (U n).visc h0
    obtain ⟨v,hv,-⟩ := trace_limit (b := fun n x => prim (U n).r x) (a := prim r)
      hq (fun _ hx => prim_limit hr hx) hc
    exact ⟨v,hv⟩
  obtain ⟨p,hp,σ,hσ,ht⟩ := trace_limit (c := fun n => (U n).p)
    (b := fun n x => x + prim (U n).g x - x*prim (U n).q x)
    (a := fun x => x + prim g x - x*prim q x) hw
    (fun x hx => ((prim_limit hg hx).const_add (x:ℂ)).sub
      ((prim_limit hq hx).const_mul (x:ℂ)))
    (fun n => by filter_upwards [(U n).flux] with x hx; rw [hx]; ring)
  let A : Layer P := ⟨p,g,w,q,r,by filter_upwards [hp] with x hx; rw [hx]; ring,vr,er⟩
  have e : cost l A = -H P l := by
    apply tendsto_nhds_unique _ (h.comp hσ)
    exact (((((Complex.continuous_re.continuousAt.tendsto.comp ht).const_mul (-2)).add
      ((hg.comp hσ).norm.pow 2)).add (((hw.comp hσ).norm.pow 2).const_mul l)).add
      (((hq.comp hσ).norm.pow 2).const_mul (l^2))).add
      (((hr.comp hσ).norm.pow 2).const_mul (P*l))
  exact ⟨A,e,fun _ he => unique hP hl he e⟩
end Stagnation.Layer
