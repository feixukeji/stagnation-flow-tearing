import Stagnation.Combine
import Stagnation.Short

/-! The remaining estimates involve only solutions of the single-wave
Cauchy problems. The assembly needs no further well-posedness assumption. -/
namespace Stagnation

theorem remaining
    (band : ∀ P : ℝ, 0 ≤ P → ∀ T > 0, GrowingBand P T)
    (tails : ∀ P : ℝ, 0 ≤ P → ∀ T > 0, OutsideBand P T)
    (upper : ∀ P : ℝ, 0 ≤ P → ShortUpper P)
    (lower : ∀ P : ℝ, 0 ≤ P → ShortLower P) :
    TheoremA ∧ TheoremB ∧ PropositionTimes :=
  linear_of_estimates
    (fun P hp T ht => wave_estimate ht (band P hp T ht))
    (fun P hp T ht => terminal_of_bands hp ht (band P hp T ht) (tails P hp T ht))
    (fun T ht => gap_of_outside ht (tails 0 le_rfl T ht))
    (fun P hp => short_of_modes hp (upper P hp) (lower P hp))

end Stagnation
