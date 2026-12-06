import SuffixCapacity

namespace Erdos142Interval90.SuffixSearch
open FourTermInterval FourTermInterval.GroupedMask

/-- Each entry carries its own proof on selections in the physical 23-site
interval. An incomplete tree still supplies an admissible score. -/
inductive BoundTree where
  | empty
  | node (lower : BoundTree) (key value : Nat) (valid : Local 23 key value) (upper : BoundTree)

def BoundTree.lookup : BoundTree → Nat → Nat
  | .empty, word => simpleCap word
  | .node lower key value _ upper, word =>
    if word < key then lower.lookup word else if word = key then value else upper.lookup word

theorem BoundTree.local_bound (tree : BoundTree)
    (interval : ∀ s : Nat → Bool, Free s 23 → count s 0 23 ≤ 14) (word : Nat) :
    Local 23 word (tree.lookup word) := by
  induction tree with
  | empty => exact refined_local interval 0 word
  | node lower key value valid upper ihLower ihUpper =>
    by_cases lt : word < key
    · simpa only [BoundTree.lookup,if_pos lt] using ihLower
    · by_cases eq : word = key
      · subst word
        rw [BoundTree.lookup, if_neg (Nat.lt_irrefl key), if_pos (show key = key from rfl)]
        exact valid
      · simpa only [BoundTree.lookup,if_neg lt,if_neg eq] using ihUpper

theorem BoundTree.oracle (tree : BoundTree)
    (interval : ∀ s : Nat → Bool, Free s 23 → count s 0 23 ≤ 14) :
    Oracle 23 tree.lookup := fun word _ => tree.local_bound interval word

theorem cached_value {word value : Nat}
    (interval : ∀ s : Nat → Bool, Free s 23 → count s 0 23 ≤ 14) (fuel : Nat)
    (checked : refinedCap fuel word = value) : Local 23 word value := by
  rw [← checked]
  exact refined_local interval fuel word

end Erdos142Interval90.SuffixSearch
