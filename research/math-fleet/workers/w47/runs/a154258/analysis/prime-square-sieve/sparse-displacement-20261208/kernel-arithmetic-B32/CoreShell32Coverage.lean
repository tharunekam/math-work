module
prelude
public import CoreShell32Meaning

@[expose] public section
namespace A154258.CoreShell32
def Covers (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → ∀ j, Eligible i j → Witness i j

theorem cover_one (i : Nat) (h : ∀ j, Eligible i j → Witness i j) : Covers i (i+1) := by
  intro k hlo hhi
  have same : k = i := by omega
  subst k
  exact h

theorem cover_join {a b c : Nat} (l : Covers a b) (r : Covers b c) : Covers a c := by
  intro i hlo hhi
  exact if h : i < b then l i hlo h else r i (by omega) hhi
end A154258.CoreShell32
