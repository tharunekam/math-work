import Init

/-!
A fixed-width binary addition lemma for the W403 wide-tail calculation.
Words are stored least significant digit first. The final carry is dropped.
-/

namespace AdjacentMoments.WideTail

abbrev Columns := List (Bool × Bool)

private def val (b : Bool) : Nat := if b then 1 else 0

def initialRun : Columns → Nat
  | [] => 0
  | (true, _) :: rest => 1 + initialRun rest
  | (false, _) :: _ => 0

def Bounded (limit : Nat) : Columns → Prop
  | [] => True
  | d :: rest => initialRun (d :: rest) ≤ limit ∧ Bounded limit rest

def leftPopulation : Columns → Nat
  | [] => 0
  | (a, _) :: rest => val a + leftPopulation rest

def rightPopulation : Columns → Nat
  | [] => 0
  | (_, b) :: rest => val b + rightPopulation rest

private def addBit (a b carry : Bool) : Bool × Bool :=
  ((a != b) != carry, (a && b) || (carry && (a || b)))

def outputPopulation : Columns → Bool → Nat
  | [], _ => 0
  | (a, b) :: rest, carry =>
    val (addBit a b carry).1 + outputPopulation rest (addBit a b carry).2

private theorem initialRun_le {limit : Nat} {word : Columns} (h : Bounded limit word) :
    initialRun word ≤ limit := by
  cases word with
  | nil => simp [initialRun]
  | cons d rest => exact h.1

/-- An incoming carry can erase the first run of ones. Each added bit may
erase at most one further run, up to the prescribed length bound. -/
theorem truncated_add_with_carry (limit : Nat) (word : Columns) :
    Bounded limit word → ∀ carry : Bool,
      leftPopulation word ≤ outputPopulation word carry + limit * rightPopulation word +
        (if carry then initialRun word else 0) := by
  induction word with
  | nil => simp [leftPopulation, rightPopulation, outputPopulation, initialRun]
  | cons digit rest ih =>
    rcases digit with ⟨a, b⟩
    intro h carry
    have front := h.1
    have next := initialRun_le h.2
    have off := ih h.2 false
    have on := ih h.2 true
    cases a <;> cases b <;> cases carry <;>
      simp [leftPopulation, rightPopulation, outputPopulation, initialRun, addBit,
        val, Nat.mul_add] at front off on ⊢ <;> omega

/-- The finite-word bound includes overflow at the most significant column. -/
theorem truncated_add_population (limit : Nat) (word : Columns)
    (h : Bounded limit word) :
    leftPopulation word ≤ outputPopulation word false + limit * rightPopulation word := by
  simpa using truncated_add_with_carry limit word h false

#print axioms truncated_add_with_carry
#print axioms truncated_add_population

end AdjacentMoments.WideTail
