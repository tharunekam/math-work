import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace RamseyPatternCounts

open scoped BigOperators

variable {X H : Type*} [DecidableEq H]

def multiplicity (s : Finset X) (tag : X → H) (h : H) : ℕ :=
  (s.filter fun x => tag x = h).card

/-- Two ordered samples exhibit the same pattern exactly when their
common pattern contributes to this sum of squares of fiber sizes. -/
theorem collisions_eq_sum_sq [Fintype H] (s : Finset X) (tag : X → H) :
    (∑ x ∈ s, multiplicity s tag (tag x)) =
      ∑ h : H, (multiplicity s tag h) ^ 2 := by
  calc
    _ = ∑ h : H, ∑ _x ∈ s.filter (fun x => tag x = h), multiplicity s tag h :=
      (Finset.sum_fiberwise' s tag (multiplicity s tag)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      calc
        _ = (s.filter fun x => tag x = h).card * multiplicity s tag h :=
          Finset.sum_const_nat (fun _ _ => rfl)
        _ = _ := (pow_two _).symm

theorem multiplicity_mono (tag : X → H) (h : H) {s t : Finset X} (hst : s ⊆ t) :
    multiplicity s tag h ≤ multiplicity t tag h := by
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨hst (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

/-- Exact integer form of collision monotonicity under deleting samples. -/
theorem collisions_mono [Fintype H] (tag : X → H) {s t : Finset X} (hst : s ⊆ t) :
    (∑ x ∈ s, multiplicity s tag (tag x)) ≤
      ∑ x ∈ t, multiplicity t tag (tag x) := by
  rw [collisions_eq_sum_sq, collisions_eq_sum_sq]
  apply Finset.sum_le_sum
  intro h _
  have bound := multiplicity_mono tag h hst
  simpa only [pow_two] using Nat.mul_le_mul bound bound

/-- The labeled off-diagonal entries of an undirected graph sampled by
an injection. Using only i < j removes diagonal and orientation duplication. -/
def upperPattern {k : ℕ} {V : Type*} (edge : V → V → Bool) (sample : Fin k ↪ V) :
    {p : Fin k × Fin k // p.1 < p.2} → Bool :=
  fun p => edge (sample p.val.1) (sample p.val.2)

/-- Integer collision count for actual finite injective vertex samples
after trimming vertices. The two sample families may be arbitrary. -/
theorem induced_collisions_mono {k : ℕ} {V : Type*} (edge : V → V → Bool)
    {s t : Finset (Fin k ↪ V)} (hst : s ⊆ t) :
    (∑ x ∈ s, multiplicity s (upperPattern edge) (upperPattern edge x)) ≤
      ∑ x ∈ t, multiplicity t (upperPattern edge) (upperPattern edge x) :=
  collisions_mono (upperPattern edge) hst

end RamseyPatternCounts

#print axioms RamseyPatternCounts.collisions_eq_sum_sq
#print axioms RamseyPatternCounts.multiplicity_mono
#print axioms RamseyPatternCounts.collisions_mono
#print axioms RamseyPatternCounts.induced_collisions_mono
