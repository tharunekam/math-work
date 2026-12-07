module
prelude
public import Init.Data.Nat.Lemmas
public import Init.RCases
public import Init.ByCases
@[expose] public section

namespace Erdos41.TripleOrbitCounts

/-- One ordered image of a three-slot representation. -/
def slot (a b c x y z : Nat) : Prop := x = a ∧ y = b ∧ z = c

instance (a b c x y z : Nat) : Decidable (slot a b c x y z) :=
  inferInstanceAs (Decidable (x = a ∧ y = b ∧ z = c))

def tick (p : Prop) [Decidable p] : Nat := if p then 1 else 0

def evenCount (a b c x y z : Nat) : Nat :=
  tick (slot a b c x y z) + tick (slot b c a x y z) + tick (slot c a b x y z)

def oddCount (a b c x y z : Nat) : Nat :=
  tick (slot a c b x y z) + tick (slot b a c x y z) + tick (slot c b a x y z)

def images (a b c x y z : Nat) : Prop :=
  slot a b c x y z ∨ slot b c a x y z ∨ slot c a b x y z ∨
  slot a c b x y z ∨ slot b a c x y z ∨ slot c b a x y z

instance (a b c x y z : Nat) : Decidable (images a b c x y z) := by
  unfold images
  infer_instance

/-- The two parity counts give the exact orbit indicator and the fourfold
all-equal correction. The product counts the nine even-odd pairings. -/
theorem corrected (a b c x y z : Nat) :
    tick (images a b c x y z) + evenCount a b c x y z * oddCount a b c x y z =
      evenCount a b c x y z + oddCount a b c x y z +
      4 * tick (a = b ∧ b = c ∧ x = a ∧ y = a ∧ z = a) := by
  match Decidable.em (images a b c x y z) with
  | .inl h =>
    have hv : tick (images a b c x y z) = 1 := if_pos h
    rw [hv]
    rcases h with h | h | h | h | h | h <;> rcases h with ⟨hx,hy,hz⟩ <;> subst x <;> subst y <;> subst z
    all_goals
      by_cases ab : a = b <;> by_cases ac : a = c <;> by_cases bc : b = c <;>
        simp_all [evenCount,oddCount,tick,slot,eq_comm]
  | .inr h =>
    have noAll : ¬ (a = b ∧ b = c ∧ x = a ∧ y = a ∧ z = a) := by
      rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact h (Or.inl ⟨rfl,rfl,rfl⟩)
    have hv : tick (images a b c x y z) = 0 := if_neg h
    rw [hv]
    unfold images at h
    simp only [not_or] at h
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := h
    simp [evenCount,oddCount,tick,a₁,a₂,a₃,a₄,a₅,a₆,noAll]

end Erdos41.TripleOrbitCounts
#print axioms Erdos41.TripleOrbitCounts.corrected
