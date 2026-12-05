prelude
import CountBlock1024

namespace Rule30Packed

/-- A certificate for the actual single-black-cell recurrence, independent of how its rows are represented. -/
theorem cumulative_from_seed
    (state : Nat → Int → Bool)
    (seed : ∀ i, state 0 i = decide (i=0))
    (step : ∀ t i, state (t+1) i = (state t (i-1) ^^ (state t i || state t (i+1))))
    (n : Nat) : count (fun t => state t 0) n = (prefixState n).2 := by
  have bit (t : Nat) : (packed t).testBit t=state t 0 := by
    simpa [read] using orbit_correct state seed step t 0
  have stream : (fun t => state t 0)=(fun t => (packed t).testBit t) := funext (fun t => (bit t).symm)
  rw [stream,prefix_eq]

theorem first_1024_from_seed
    (state : Nat → Int → Bool)
    (seed : ∀ i, state 0 i = decide (i=0))
    (step : ∀ t i, state (t+1) i = (state t (i-1) ^^ (state t i || state t (i+1)))) :
    count (fun t => state t 0) 1024 = 490 := by
  rw [cumulative_from_seed state seed step,countBlock1024]

end Rule30Packed

#print axioms Rule30Packed.cumulative_from_seed
#print axioms Rule30Packed.first_1024_from_seed
