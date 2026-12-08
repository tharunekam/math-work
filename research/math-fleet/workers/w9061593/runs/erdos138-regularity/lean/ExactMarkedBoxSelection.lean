module
prelude
public import Init.Data.List.Lemmas
public import Init.ByCases
public import Init.RCases

public section

namespace E138Regularity.PhysicalProbeSampling

/-- Each pair records the number of original marks and the full volume of
one disjoint box. Integer cross multiplication retains the exact density. -/
@[expose] def totalBoxMarks : List (Nat × Nat) → Nat
  | [] => 0
  | x :: xs => x.1 + totalBoxMarks xs

@[expose] def totalBoxVolume : List (Nat × Nat) → Nat
  | [] => 0
  | x :: xs => x.2 + totalBoxVolume xs

theorem marked_box_or_strict_deficit (numerator denominator : Nat) (x : Nat × Nat)
    (xs : List (Nat × Nat)) :
    (∃ c ∈ x :: xs, c.2*numerator ≤ c.1*denominator) ∨
      totalBoxMarks (x :: xs)*denominator < totalBoxVolume (x :: xs)*numerator := by
  induction xs generalizing x with
  | nil =>
    by_cases h : x.2*numerator ≤ x.1*denominator
    · exact Or.inl ⟨x,List.Mem.head [],h⟩
    · exact Or.inr (by simpa [totalBoxMarks,totalBoxVolume] using Nat.lt_of_not_ge h)
  | cons y ys tail =>
    by_cases h : x.2*numerator ≤ x.1*denominator
    · exact Or.inl ⟨x,List.Mem.head _,h⟩
    · cases tail y with
      | inl chosen =>
        obtain ⟨c,member,good⟩ := chosen
        exact Or.inl ⟨c,List.Mem.tail x member,good⟩
      | inr deficit =>
        right
        change (x.1+totalBoxMarks (y::ys))*denominator <
          (x.2+totalBoxVolume (y::ys))*numerator
        rw [Nat.add_mul,Nat.add_mul]
        exact Nat.add_lt_add (Nat.lt_of_not_ge h) deficit

/-- In a nonempty family whose total original marks attain the stated
rational density, one of the actual boxes attains the same density. -/
theorem exact_marked_box_selection (numerator denominator : Nat) (x : Nat × Nat)
    (xs : List (Nat × Nat))
    (mass : totalBoxVolume (x::xs)*numerator ≤ totalBoxMarks (x::xs)*denominator) :
    ∃ c ∈ x::xs, c.2*numerator≤c.1*denominator := by
  cases marked_box_or_strict_deficit numerator denominator x xs with
  | inl chosen => exact chosen
  | inr deficit => exact False.elim (Nat.not_lt_of_ge mass deficit)

end E138Regularity.PhysicalProbeSampling
