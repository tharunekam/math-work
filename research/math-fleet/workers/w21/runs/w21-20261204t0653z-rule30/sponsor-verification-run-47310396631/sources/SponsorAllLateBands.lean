module

public import Ruliology.CellularAutomata.Rule30HorizontalVocabulary

/-!
# A bounded band detects each fixed physical lag at every late age

The two substantive results are from the Wolfram Institute Rule 30 Prize
Kit at commit 9cf48d591785a51168f591c763de379ae7bb22b6. The local
return model and the unconditional periodic-strip barrier are composed
here on the same finite interval. Depth is measured from the earlier
row's left edge, and the two rows are compared at one physical site.
-/

@[expose] public section

namespace MathFleetW21Rule30.SponsorBands

open Ruliology.CellularAutomata
open Rule30Jen Rule30LeftUnbounded Rule30HorizontalVocabulary

/-- At a fixed positive lag every sufficiently late age has a physical
disagreement in some fixed finite band beyond any prescribed depth. -/
theorem fixed_lag_band (p b : Nat) (hp : 0 < p) :
    ∃ e t0 : Nat, ∀ t : Nat, t0 ≤ t → ∃ j : Nat, b ≤ j ∧ j ≤ e ∧
      cell t ((j : Int) - t) ≠ cell (t+p) ((j : Int) - t) := by
  let N := 2^(2*p)
  obtain ⟨E, _, T, barrier⟩ :=
    BackwardBarrier.no_periodic_strip (b+N) (lcmAll N) (lcmAll_pos N)
  refine ⟨b+N+E, T, ?_⟩
  intro t ht
  apply Classical.byContradiction
  intro none
  have same (j : Int) (lo : (b : Int) ≤ j) (hi : j ≤ ((b+N+E : Nat) : Int)) :
      cell t (j-t) = cell (t+p) (j-t) := by
    apply Classical.byContradiction
    intro different
    have nonnegative : 0 ≤ j := by omega
    apply none
    refine ⟨j.toNat, by omega, by omega, ?_⟩
    simpa only [Int.toNat_of_nonneg nonnegative] using different
  obtain ⟨q, pos, small, y, period, matchCells⟩ :=
    EdgePeriod.local_return_model (b := b) (E := E) (a := t) hp same
  exact barrier t ht y
    (ParityBarrier.periodic_multiple period (dvd_lcmAll N q pos small)) matchCells

end MathFleetW21Rule30.SponsorBands
