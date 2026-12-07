prelude
import FiveHardGuard

/-! Weighted degree bounds for the four- and five-direction cases, allowing either
of the two exceptional neighborhood profiles in each direction as a witness. -/
namespace W113.FiveDirectionGuard
open W113.FiveHardGuard

set_option maxHeartbeats 0
set_option maxRecDepth 10000

def four (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Nat :=
  7 * count b0 +
    5 * count b1 +
    5 * count b2 +
    7 * count b3 +
    3 * count b4 +
    4 * count b5 +
    4 * count b6 +
    4 * count b7 +
    4 * count b8 +
    6 * count b9 +
    4 * count b10 +
    4 * count (!b0 && !b7 && !b8) +
    2 * count (!b1 && !b8 && !b9) +
    2 * count (!b2 && !b5 && !b9) +
    4 * count (!b3 && !b5 && !b6)

def five (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Nat :=
  count b0 +
    count b1 +
    count b2 +
    count b3 +
    count b4 +
    count b5 +
    count b6 +
    count b7 +
    count b8 +
    count b9 +
    count (!b0 && !b7 && !b8) +
    count (!b1 && !b8 && !b9) +
    count (!b2 && !b5 && !b9) +
    count (!b3 && !b5 && !b6) +
    count (!b4 && !b6 && !b7)

def guard (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool :=
  given (legal b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) (both (decide (four b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ≤ 22))
    (decide (five b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ≤ 5)))

def census : Bool :=
  all fun b0 => all fun b1 => all fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10

theorem checked : W113.FiveDirectionGuard.census = true := rfl

theorem bounds (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) (h : legal b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 = true) :
    four b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ≤ 22 ∧ five b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ≤ 5 := by
  have h0 := pick (fun b0 => all fun b1 => all fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) W113.FiveDirectionGuard.checked b0
  have h1 := pick (fun b1 => all fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h0 b1
  have h2 := pick (fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h1 b2
  have h3 := pick (fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h2 b3
  have h4 := pick (fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h3 b4
  have h5 := pick (fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h4 b5
  have h6 := pick (fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h5 b6
  have h7 := pick (fun b7 => all fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h6 b7
  have h8 := pick (fun b8 => all fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h7 b8
  have h9 := pick (fun b9 => all fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h8 b9
  have h10 := pick (fun b10 => W113.FiveDirectionGuard.guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h9 b10
  have hs := strip _ _ h10 h
  exact ⟨of_decide_eq_true (left _ _ hs), of_decide_eq_true (right _ _ hs)⟩

theorem soft0 : four true false false false false false false true true false false = 21 ∧
    five true false false false false false false true true false false = 5 := ⟨rfl, rfl⟩

theorem soft1 : four false true false false false false false false true true false = 19 ∧
    five false true false false false false false false true true false = 5 := ⟨rfl, rfl⟩

theorem soft2 : four false false true false false true false false false true false = 19 ∧
    five false false true false false true false false false true false = 5 := ⟨rfl, rfl⟩

theorem soft3 : four false false false true false true true false false false false = 21 ∧
    five false false false true false true true false false false false = 5 := ⟨rfl, rfl⟩

theorem soft4 : four false false false false true false true true false false false = 15 ∧
    five false false false false true false true true false false false = 5 := ⟨rfl, rfl⟩

theorem hard0 : four true false false false false true false true true false false = 19 ∧
    five true false false false false true false true true false false = 4 := ⟨rfl, rfl⟩

theorem hard1 : four false true false false false false true false true true false = 19 ∧
    five false true false false false false true false true true false = 4 := ⟨rfl, rfl⟩

theorem hard2 : four false false true false false true false true false true false = 19 ∧
    five false false true false false true false true false true false = 4 := ⟨rfl, rfl⟩

theorem hard3 : four false false false true false true true false true false false = 19 ∧
    five false false false true false true true false true false false = 4 := ⟨rfl, rfl⟩

theorem hard4 : four false false false false true false true true false true false = 17 ∧
    five false false false false true false true true false true false = 4 := ⟨rfl, rfl⟩

#print axioms W113.FiveDirectionGuard.checked
#print axioms bounds
#print axioms soft0
#print axioms hard0
end W113.FiveDirectionGuard
