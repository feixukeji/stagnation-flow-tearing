import Stagnation.Reduction
import Stagnation.Grow.Band
import Stagnation.Grow.Outside
import Stagnation.Early2.Lower

/-! The linear results for the stagnation-point sheet. `Stagnation.linear`
is the solution operator; the theorem `linear` lives at the root. -/
open Stagnation

theorem linear : TheoremA ∧ TheoremB ∧ PropositionTimes :=
  remaining (fun _ hp _ ht => Grow.growingBand hp ht)
    (fun _ hp _ ht => Grow.outside hp ht)
    (fun _ => All.shortUpper) (fun _ => Early2.shortLower)
