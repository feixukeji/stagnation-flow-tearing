import Stagnation.Grow.Scales
import Stagnation.All.Small

/-! Comparison between the frozen phase in material time and the
dimensional integral of the limiting rate, also for q approaching 0. -/
open Set Filter Topology Stagnation.Comoving
noncomputable section
namespace Stagnation.Grow
variable {P S K b η t u v : ℝ}

theorem q_decr (hs : 0 < S) (hk : 0 < K) (ht : 0 ≤ t) :
    normalized S (Wave.K K t) ≤ normalized S K := by
  rw [norm_at]
  exact mul_le_of_le_one_right (norm_positive hs hk).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

theorem speed_decr (hk : 0 < K) (ht : 0 ≤ t) :
    speed (Wave.K K t) ≤ speed K := by
  rw [speed_at hk]
  exact mul_le_of_le_one_right (speed_pos hk).le (Real.exp_le_one_iff.mpr (by linarith))

theorem clock_ge (t : ℝ) : t ≤ clock t := by
  unfold clock; linarith [Real.add_one_le_exp (2*t)]

theorem rate_variation (hp : 0 ≤ P) (hb : 0 < b) (he : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ u ∈ Icc 0 δ, clock u ≤ (1+η)*u ∧
      ∀ q ∈ Ioc 0 b, |Real.exp (-2*u/3)*root P (mu (q*Real.exp (-u))) - root P (mu q)| ≤ 2*η := by
  have cm : Continuous mu := by unfold mu; fun_prop
  have hj := J_pos
  have hβ := β_pos
  have c : ContinuousOn (fun q => root P (mu q)) (Icc 0 b) :=
    (root_cont hp).comp cm.continuousOn fun x hx => mem_Ici.mpr (by
      have := hx.1; unfold mu; positivity)
  obtain ⟨r,hr,w⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous c) η he
  let δ := min 1 (min η (min (r/(2*b)) (Real.log (1+η)/2)))
  have h : 0 < Real.log (1+η) := Real.log_pos (by linarith)
  have d : 0 < δ := lt_min one_pos (lt_min he (lt_min (by positivity) (by positivity)))
  refine ⟨δ,d,min_le_left _ _,fun u hu => ?_⟩
  have up := hu.1
  obtain ⟨j,l⟩ := le_min_iff.mp (le_min_iff.mp hu.2).2
  obtain ⟨a,t⟩ := le_min_iff.mp l
  constructor
  · refine (All.clock_le (show u ∈ Icc 0 u from ⟨up,le_rfl⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr
      (show 2*u ≤ Real.log (1+η) by linarith)).trans_eq (Real.exp_log (by positivity))) up
  intro q hq
  have p := hq.1
  have qp := mul_pos p (Real.exp_pos (-u))
  have a0 := mul_le_of_le_one_right p.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr up))
  have y : dist (q*Real.exp (-u)) q < r := by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr a0)]
    have z := (le_div_iff₀ (by positivity)).mp a
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) p.le,
      mul_le_mul_of_nonneg_right hq.2 up]
  have z := w _ (show q*Real.exp (-u) ∈ Icc 0 b from ⟨qp.le,a0.trans hq.2⟩)
    _ (Ioc_subset_Icc_self hq) y
  rw [Real.dist_eq] at z
  obtain ⟨z1,z2⟩ := abs_lt.mp z
  obtain ⟨rp,rr,-⟩ := root_spec hp (mu_pos qp).le
  have e : 1-η ≤ Real.exp (-2*u/3) := by linarith [Real.add_one_le_exp (-2*u/3)]
  have f : Real.exp (-2*u/3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right e rp.le,
    mul_le_mul_of_nonneg_right f rp.le,mul_le_mul_of_nonneg_left rr he.le]

theorem phase_step (hp : 0 ≤ P) (hb : 0 < b) (he : 0 < η) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ S > 0, ∀ K > 0, normalized S K ≤ b →
      ∀ t ≥ 0, ∀ u ∈ Icc 0 δ, ∀ l ∈ Ioc (0:ℝ) 2,
      |l-root P (mu (normalized S (Wave.K K t)))| ≤ η →
      |2*(l/(current K t)^2)*clock u -
        2*(phaseIntegral P S K (t+u) - phaseIntegral P S K t)| ≤ 10*η*speed K*u := by
  obtain ⟨δ,hδ,p,h⟩ := rate_variation hp hb he
  refine ⟨δ,⟨hδ,p⟩,fun S hs K hk q t ht u hu l hl w => ?_⟩
  have up := hu.1
  have kp := K_pos hk t
  have q0 := norm_positive hs hk
  have q1 := norm_positive hs kp
  have hw := W_pos hs
  let m := speed (Wave.K K t)
  have mp : 0 < m := speed_pos kp
  have mc : m ≤ speed K := speed_decr hk ht
  have vp (x : ℝ) (hx : x ∈ Icc t (t+u)) :
      |W S*path P (normalized S K) x-m*l| ≤ 3*η*m := by
    have z := (h (x-t) ⟨sub_nonneg.mpr hx.1,by linarith [hu.2,hx.2]⟩).2
      _ ⟨q1,(q_decr hs hk ht).trans q⟩
    rw [scale_rate hs hk,show Wave.K K x = Wave.K (Wave.K K t) (x-t) by
      rw [← K_add,add_sub_cancel],speed_at kp,norm_at S (Wave.K K t)]
    change |m * _ * _ - m*l| ≤ _
    rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos mp,mul_comm (3*η)]
    apply mul_le_mul_of_nonneg_left _ mp.le
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp z).1,(abs_le.mp z).2,(abs_le.mp w).1,(abs_le.mp w).2]
  obtain ⟨a,c⟩ := I_bounds hp q0 (show t ≤ t+u by linarith)
    (a := (m*l-3*η*m)/W S) (b := (m*l+3*η*m)/W S)
    (fun x hx => (div_le_iff₀ hw).mpr (by linarith [(abs_le.mp (vp x hx)).1]))
    (fun x hx => (le_div_iff₀ hw).mpr (by linarith [(abs_le.mp (vp x hx)).2]))
  rw [← mul_div_assoc,div_le_iff₀ hw] at a
  rw [← mul_div_assoc,le_div_iff₀ hw] at c
  have v : l/(current K t)^2 = m*l := by
    rw [div_eq_iff (sq_pos_of_pos (current_pos hk _)).ne',mul_right_comm]
    unfold m current; rw [speed_width kp,one_mul]
  have lp := hl.1
  have i := mul_le_mul_of_nonneg_left (clock_ge u) (mul_pos mp lp).le
  have j := mul_le_mul_of_nonneg_left (h u hu).1 (mul_pos mp lp).le
  rw [v,abs_le]
  unfold phaseIntegral
  constructor <;> linarith only [i,j,a,c,mul_le_mul_of_nonneg_right hl.2
    (by positivity : 0 ≤ η*m*u),mul_le_mul_of_nonneg_right mc (by positivity : 0 ≤ η*u),
    show 0 ≤ η*m*u by positivity]

end Stagnation.Grow
