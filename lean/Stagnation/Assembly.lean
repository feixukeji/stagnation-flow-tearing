import Stagnation.Cauchy
import Stagnation.Optimal
import Stagnation.Bands
import Stagnation.Terminal
import Stagnation.Threshold

/-! Reduction of the three statements to estimates on the concrete
Cauchy problems. This file does not supply those PDE estimates. -/
namespace Stagnation

theorem linear_of_estimates
    (wave : ∀ P : ℝ, 0 ≤ P → ∀ T > 0, WaveEstimate P T)
    (terminal : ∀ P : ℝ, 0 ≤ P → ∀ T > 0, TerminalBounds P T)
    (tail : ∀ T > 0, TailGap T)
    (short : ∀ P : ℝ, 0 ≤ P → ShortPeak P 1) :
    TheoremA ∧ TheoremB ∧ PropositionTimes := by
  have a : TheoremA := by
    intro P hP
    refine ⟨wellPosed hP, layerLaw hP, maxima hP, root_origin, fun T ht => ?_⟩
    have fixed := fixed_of_terminal ht (terminal P hP T ht)
    have compact := compact_of_waves (wave P hP T ht)
    refine ⟨fixed, compact, ?_, quarter_of_waves hP ht (wave P hP T ht)⟩
    rintro rfl
    exact optimal_of_gap ht fixed compact (tail T ht)
  have b : TheoremB := by
    intro P hP
    refine ⟨wellPosed hP, fun T ht => ⟨?_,late_of_terminal hP (wellPosed hP) (short P hP)
      (terminal P hP T ht)⟩⟩
    obtain ⟨c,hc,C,hC,h⟩ := short P hP
    refine ⟨c,hc,C,hC,?_⟩
    filter_upwards [h,W_top.eventually (Filter.eventually_ge_atTop 1)] with S hs hw
    intro t ht h
    exact hs t ⟨ht.1,by nlinarith [ht.1]⟩ h
  exact ⟨a,b,times_of_B b⟩

end Stagnation
