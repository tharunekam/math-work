module

public import SegmentSieveCore
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover

/-- Explicit certificates for a translated interval containing this input. -/
def Certified (limit n : Nat) : Prop :=
  ∃ (origin lower upper flags qs : Nat) (rows : List (Nat × Nat × Nat)),
    3 ≤ origin ∧ origin+upper < qs^2 ∧
    (divisorsBelow qs).all (testPrime flags origin upper) = true ∧
    rowBudget limit rows = true ∧ coverTest flags lower upper rows = true ∧
    origin+lower ≤ n ∧ n ≤ origin+upper

def Covers (limit a b : Nat) : Prop := ∀ n, a ≤ n → n ≤ b → Certified limit n

theorem join {limit a b c : Nat} (left : Covers limit a b) (right : Covers limit (b+1) c) :
    Covers limit a c := by
  intro n lo hi
  by_cases h : n ≤ b
  · exact left n lo h
  · exact right n (by omega) hi

#print axioms join
end A154258.SegmentedPrimeCover
