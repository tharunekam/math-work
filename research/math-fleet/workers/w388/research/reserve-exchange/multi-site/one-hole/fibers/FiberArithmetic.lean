prelude
import Init.Omega

namespace W388FiberCounts

/-- Number of additional size-k classes beyond the first class in each row. -/
def extraTotal : List Nat → Nat
  | [] => 0
  | e :: es => e + extraTotal es

/-- Select one class independently from each row, which has e+1 choices. -/
def choices : List Nat → Nat
  | [] => 1
  | e :: es => (e+1) * choices es

theorem three_distinct_rows (total e₀ e₁ e₂ : Nat)
    (distinct : e₀+e₁+e₂ ≤ total)
    (off₀ : total ≤ e₀+1) (off₁ : total ≤ e₁+1) (off₂ : total ≤ e₂+1) :
    total ≤ 1 := by omega

theorem small_product (es : List Nat) (h : extraTotal es ≤ 1) :
    choices es = 1+extraTotal es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e + extraTotal es ≤ 1 at h
    change (e+1)*choices es = 1+(e+extraTotal es)
    rw [ih (by omega)]
    have split : e = 0 ∨ extraTotal es = 0 := by omega
    cases split with
    | inl head => simp [head]
    | inr tail => simp [tail,Nat.add_comm]

/-- Three different colors suffice once the pairwise intersection injection gives
    the three outside-class inequalities. The geometric injection is in the paper. -/
theorem at_most_two_lifts (es : List Nat) (e₀ e₁ e₂ : Nat)
    (distinct : e₀+e₁+e₂ ≤ extraTotal es)
    (off₀ : extraTotal es ≤ e₀+1) (off₁ : extraTotal es ≤ e₁+1)
    (off₂ : extraTotal es ≤ e₂+1) : choices es ≤ 2 := by
  have ht := three_distinct_rows (extraTotal es) e₀ e₁ e₂ distinct off₀ off₁ off₂
  rw [small_product es ht]
  omega

/-- Number of unordered pairs among the d row owners of one site. -/
def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

theorem repetitions_le_pairs (d : Nat) : d-1 ≤ pairs d := by
  cases d with
  | zero => decide
  | succ n =>
    change n + 1 - 1 ≤ pairs n + n
    omega

theorem exact_repetition_has_at_most_two_owners (d : Nat) (h : pairs d = d-1) :
    d ≤ 2 := by
  cases d with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ t =>
        change (pairs t + t + (t+1)) + (t+2) = (t+3)-1 at h
        omega

#print axioms three_distinct_rows
#print axioms small_product
#print axioms at_most_two_lifts
#print axioms repetitions_le_pairs
#print axioms exact_repetition_has_at_most_two_owners

end W388FiberCounts
