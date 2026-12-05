import LeadingMoment

namespace AdjacentMoments.HighTail
open LeadingMoment

def pairs : List Nat → Nat
  | [] => 0
  | x :: xs => x * xs.sum + pairs xs

/-- Through quadratic order, adjoining arbitrary weights sharing a factor has
    coefficients given by the next two moment orders of the unchanged list. -/
theorem expansion (base : List Nat) (M : Nat) (xs : List Nat) (d : Nat) :
    ∃ r, moment d (xs.map (M * ·) ++ base) =
      moment d base + d*M*xs.sum*moment (d+1) base +
      d*(d+1)*M*M*pairs xs*moment (d+2) base + M*M*M*r := by
  induction xs generalizing d with
  | nil => exact ⟨0, by simp [pairs]⟩
  | cons x xs ih =>
    obtain ⟨r, hr⟩ := ih d
    obtain ⟨t, ht⟩ := ih (d+1)
    refine ⟨r+d*x*((d+1)*(d+2)*pairs xs*moment (d+3) base + M*t), ?_⟩
    simp only [List.map_cons, List.cons_append, moment, List.sum_cons, pairs]
    rw [hr, ht]
    grind

/-- The exact affine-tail comparison used in the distribution proof. -/
theorem linear_expansion (base : List Nat) (M : Nat) (xs : List Nat) (d : Nat) :
    ∃ r, moment d (xs.map (M * ·) ++ base) =
      moment d base + d*M*xs.sum*moment (d+1) base + M*M*r := by
  obtain ⟨r, hr⟩ := expansion base M xs d
  refine ⟨d*(d+1)*pairs xs*moment (d+2) base+M*r, ?_⟩
  rw [hr]
  grind

/-- Positive powers of the common weight divide the cross-multiplied
    high-word equation for any genuine finite collision. -/
theorem collision_affine (S T X Y : List Nat) (M : Nat)
    (h : moment 1 (Y.map (M * ·) ++ S) = moment 3 (X.map (M * ·) ++ T)) :
    ∃ a b : Nat, moment 1 S + M*Y.sum*moment 2 S + M*M*a =
      moment 3 T + 3*M*X.sum*moment 4 T + M*M*b := by
  obtain ⟨a, ha⟩ := linear_expansion S M Y 1
  obtain ⟨b, hb⟩ := linear_expansion T M X 3
  refine ⟨a,b,?_⟩
  simpa using ha.symm.trans (h.trans hb)

#print axioms expansion
#print axioms linear_expansion
#print axioms collision_affine
end AdjacentMoments.HighTail
