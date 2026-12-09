import PackedDefinitions

namespace E107.PackedDecision
open Fleet107 E107.PackedUnitCases

/-- The appended clause requires valuation bit `p` to have value `b`. -/
def signedUnit (p : Nat) (b : Bool) : Clause :=
  if b then ⟨2 ^ p, 0⟩ else ⟨0, 2 ^ p⟩

def branchRow (word pivot : Nat) (bit : Bool) (row : Nat) : Clause :=
  if row = 9552 then signedUnit pivot bit else dbAt word row

def branchResult (word pivot : Nat) (bit : Bool) : List Nat → Clause
  | [] => taut
  | i :: rest => resolveTail (branchRow word pivot bit) (branchRow word pivot bit i) rest

private theorem signedUnit_holds (v : Nat → Bool) (p : Nat) (b : Bool) (h : v p = b) :
    (signedUnit p b).Holds v := by
  cases b with
  | false => exact ⟨p, Or.inr ⟨by simp [signedUnit], h⟩⟩
  | true => exact ⟨p, Or.inl ⟨by simp [signedUnit], h⟩⟩

private theorem resolveTail_holds (v : Nat → Bool) (get : Nat → Clause)
    (valid : ∀ i, (get i).Holds v) (indices : List Nat) (c : Clause) (hc : c.Holds v) :
    (resolveTail get c indices).Holds v := by
  induction indices generalizing c with
  | nil => exact hc
  | cons i rest ih => exact ih _ (Clause.holds_resolve hc (valid i))

private theorem branch_holds (v : Nat → Bool) (word pivot : Nat)
    (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j)
    (value : Bool) (chosen : v pivot = value) (parents : List Nat) :
    (branchResult word pivot value parents).Holds v := by
  have rows : ∀ i, (branchRow word pivot value i).Holds v := by
    intro i
    unfold branchRow
    split
    · exact signedUnit_holds v pivot value chosen
    · unfold dbAt
      split
      · exact base i (by assumption)
      · split
        · exact signedUnit_holds v _ _ (bits _ (by assumption))
        · exact holds_taut v
  cases parents with
  | nil => exact holds_taut v
  | cons i rest => exact resolveTail_holds v _ rows rest _ (rows i)

/-- Two closed resolution chains, one under either value of a single bit,
rule out the original sign case. -/
theorem exclude_from_split (word pivot : Nat) (left right : List Nat)
    (hfalse : branchResult word pivot false left = empty)
    (htrue : branchResult word pivot true right = empty)
    (v : Nat → Bool) (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j) : False := by
  cases choice : v pivot with
  | false =>
    have holds := branch_holds v word pivot base bits false choice left
    rw [hfalse] at holds
    exact no_empty holds
  | true =>
    have holds := branch_holds v word pivot base bits true choice right
    rw [htrue] at holds
    exact no_empty holds

#print axioms exclude_from_split
end E107.PackedDecision
