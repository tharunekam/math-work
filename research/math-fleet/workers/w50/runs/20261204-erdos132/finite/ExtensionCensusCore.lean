import Init

namespace Erdos132.ExtensionCensus

/-- Read the base-eight edge labels, starting with the least significant digit. -/
def occurrences (label : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | edges + 1, packed =>
    (if packed % 8 == label then 1 else 0) + occurrences label edges (packed / 8)

def rareCount (sites colours packed : Nat) : Nat :=
  ((List.range colours).filter fun label =>
    let count := occurrences label (sites * (sites-1) / 2) packed
    decide (0 < count ∧ count ≤ sites)).length

def inBounds (colours : Nat) : Nat → Nat → Bool
  | 0, packed => packed == 0
  | edges + 1, packed => packed % 8 < colours && inBounds colours edges (packed / 8)

def checked (sites colours rare packed : Nat) : Bool :=
  let edges := sites * (sites-1) / 2
  inBounds colours edges packed &&
  (List.range colours).all (fun c => 0 < occurrences c edges packed) &&
  decide (rare ≤ rareCount sites colours packed)

theorem all_append_ok {α : Type} {p : α → Bool} {xs ys : List α}
    (left : xs.all p = true) (right : ys.all p = true) : (xs ++ ys).all p = true := by
  rw [List.all_append, left, right]

theorem checked_sound {n k r word : Nat} (h : checked n k r word = true) :
    r ≤ rareCount n k word := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

end Erdos132.ExtensionCensus
