import Stagnation.Early
import Stagnation.Inversion

namespace Stagnation

theorem thresholds_of_peak {P : ℝ} (hP : 0 ≤ P) (wp : WellPosed P)
    (sh : ShortPeak P 1) (la : ∀ T > 0, LatePeak P T) : Thresholds P := by
  refine ⟨fun _ hs _ hd _ ht => radius wp sh hs hd ht, ?_⟩
  intro ε D hp R L t hR
  refine ⟨time_short wp sh hp hR, time_transition hP wp sh (la 1 one_pos) hp,
    time_intermediate wp hP sh (la 1 one_pos) hp, ?_, fun _ h => fixed_tests wp sh hp h (la _ h)⟩
  intro a _ h u hu he
  rw [← he] at h
  exact time_fixed wp hP sh la hp hu h

theorem times_of_B (b : TheoremB) : PropositionTimes := by
  intro P hP
  obtain ⟨wp,h⟩ := b P hP
  exact ⟨wp,thresholds_of_peak hP wp (h 1 one_pos).1 fun T hT => (h T hT).2⟩

end Stagnation
