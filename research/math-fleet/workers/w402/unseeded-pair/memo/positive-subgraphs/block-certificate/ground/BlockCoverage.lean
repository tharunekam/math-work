import BlockConstants

namespace W402.BlockData

def Covered (f : Nat → Bool) (start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → f i = true

theorem scan_sound (f : Nat → Bool) (start count : Nat) (ok : scan f start count = true) :
    Covered f start (start+count) := by
  induction count generalizing start with
  | zero =>
    intro i lower upper
    omega
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp ok
    intro i lower upper
    by_cases same : i = start
    · simpa only [same] using both.1
    · exact ih (start+1) both.2 i (by omega) (by omega)

theorem join {f : Nat → Bool} {start middle stop : Nat}
    (left : Covered f start middle) (right : Covered f middle stop) : Covered f start stop := by
  intro i lower upper
  by_cases side : i < middle
  · exact left i lower side
  · exact right i (by omega) upper

end W402.BlockData
