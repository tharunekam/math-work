import PrefixCompactness

namespace Erdos66.Prefix

/-- Count ordered summands by choosing the first entry. The public count below
only enumerates first entries at most the target. -/
def firstEntries (a : Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => firstEntries a n k + if a k && a (n-k) then 1 else 0

def orderedCount (a : Nat → Bool) (n : Nat) := firstEntries a n (n+1)

theorem firstEntries_congr (a b : Nat → Bool) (n : Nat) (hab : ∀ i, i ≤ n → a i = b i)
    (k : Nat) (hk : k ≤ n+1) : firstEntries a n k = firstEntries b n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hfirst := hab k (by omega)
    have hsecond := hab (n-k) (Nat.sub_le n k)
    simp only [firstEntries, ih (by omega), hfirst, hsecond]

/-- The bounds may be arbitrary predicates on the target and its ordered
representation count. The same bounds must be used for every finite horizon. -/
theorem ordered_feasibility_iff (band : Nat → Nat → Prop) :
    (∃ a : Nat → Bool, ∀ n, band n (orderedCount a n)) ↔
    (∀ m, ∃ a : Nat → Bool, ∀ n, n ≤ m → band n (orderedCount a n)) := by
  constructor
  · rintro ⟨a, ha⟩ m
    exact ⟨a, fun n _ => ha n⟩
  · intro hf
    apply finite_to_infinite (fun n a => band n (orderedCount a n)) ?_ hf
    intro n a b hag h
    have heq : orderedCount a n = orderedCount b n :=
      firstEntries_congr a b n hag (n+1) (Nat.le_refl _)
    exact heq ▸ h

end Erdos66.Prefix

#print axioms Erdos66.Prefix.ordered_feasibility_iff
