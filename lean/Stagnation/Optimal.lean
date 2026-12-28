import Stagnation.Unique
import Stagnation.Quarter

/-! Localization of near optimal trajectories, using the strict gap away
from a compact frequency interval. -/
open Filter Set Topology
noncomputable section
namespace Stagnation
variable {T : ℝ}

def TailGap (T : ℝ) : Prop :=
  ∃ a > 0, ∃ b ≥ a, ∃ d < B 0 T, ∀ᶠ S in atTop, ∀ k > 0,
    k / S^(3/7:ℝ) ∉ Icc a b → Real.log (gain 0 S k T) / W S ≤ d

theorem I_concentration (ht : 0 < T) {a b q : ℝ} (ha : 0 < a)
    (hq : 0 < q ∧ I 0 q T = B 0 T) {r : ℕ → ℝ} (hc : ∀ᶠ n in atTop, r n ∈ Icc a b)
    (hr : Tendsto (fun n => I 0 (r n) T) atTop (𝓝 (B 0 T))) :
    Tendsto r atTop (𝓝 q) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let E := Icc a b \ Metric.ball q ε
  by_cases he : E.Nonempty
  · have k : IsCompact E := isCompact_Icc.diff Metric.isOpen_ball
    have sub : E ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1.1
    obtain ⟨x,hx,hm⟩ := k.exists_isMaxOn he ((I_cont (P := 0) le_rfl T).mono sub)
    have xq : x ≠ q := fun e => hx.2 (e.symm ▸ Metric.mem_ball_self hε)
    have g : I 0 x T < B 0 T := lt_of_le_of_ne (I_le_B le_rfl (sub hx) ht.le)
      fun h => xq ((I_unique ht).unique ⟨sub hx,h⟩ hq)
    filter_upwards [hc,hr.eventually (lt_mem_nhds g)] with n hn h
    by_contra h'
    exact h.not_ge (hm (show r n ∈ E from ⟨hn,h'⟩))
  filter_upwards [hc] with n hn
  exact of_not_not fun h => he ⟨r n,hn,h⟩

theorem optimal_of_gap (ht : 0 < T) (hf : FixedTime 0 T) (hc : OnCompacts 0 T)
    (tail : TailGap T) : Optimal T := by
  obtain ⟨q,hq,hu⟩ := I_unique ht
  refine ⟨q,hq.1,hq.2,fun r a b => hu r ⟨a,b⟩,?_⟩
  intro S k hS hk h
  let r := fun n => k n / S n^(3/7:ℝ)
  let g := fun n => Real.log (gain 0 (S n) (k n) T) / W (S n)
  have hg : Tendsto g atTop (𝓝 (B 0 T)) := by
    unfold FixedTime at hf
    simpa only [Function.comp_apply,← add_div,sub_add_cancel,zero_add,g]
      using h.add (hf.comp hS)
  obtain ⟨a,ha,b,hb,d,hd,he⟩ := tail
  have bound : ∀ᶠ n in atTop, r n ∈ Icc a b := by
    filter_upwards [hS.eventually he,hg.eventually (lt_mem_nhds hd)] with n hh h'
    exact of_not_not fun e => h'.not_ge (hh _ (hk n) e)
  apply I_concentration ht ha hq bound
  have e : Tendsto (fun n => g n - I 0 (r n) T) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [bound,hS.eventually (hc a b ha hb ε hε),
      hS.eventually (eventually_gt_atTop 0)] with n hn hn' hp
    have w := hn' (r n) hn
    have v : r n * S n^(3/7:ℝ) = k n := div_mul_cancel₀ _ (by positivity)
    rw [v] at w
    rwa [Real.dist_eq,sub_zero]
  simpa only [sub_sub_cancel, sub_zero] using hg.sub e

end Stagnation
