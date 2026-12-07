prelude
import Init.Core

/-! Every neighborhood profile on the eleven original Grötzsch marks sees at most five
of the ten non-apex marks and five representatives with the specified hard masks.
The inequality is a finite statement on eleven Booleans. -/
namespace W113.FiveHardGuard

set_option maxHeartbeats 0
set_option maxRecDepth 10000

def count : Bool → Nat
  | false => 0
  | true => 1

def legal (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool :=
  !(b0 && b1) &&
    !(b0 && b4) &&
    !(b0 && b6) &&
    !(b0 && b9) &&
    !(b1 && b2) &&
    !(b1 && b5) &&
    !(b1 && b7) &&
    !(b2 && b3) &&
    !(b2 && b6) &&
    !(b2 && b8) &&
    !(b3 && b4) &&
    !(b3 && b7) &&
    !(b3 && b9) &&
    !(b4 && b5) &&
    !(b4 && b8) &&
    !(b5 && b10) &&
    !(b6 && b10) &&
    !(b7 && b10) &&
    !(b8 && b10) &&
    !(b9 && b10)

def score (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Nat :=
  count b0 + count b1 + count b2 + count b3 + count b4 + count b5 + count b6 + count b7 + count b8 + count b9 +
  count (!b0 && !b5 && !b7 && !b8) +
  count (!b1 && !b6 && !b8 && !b9) +
  count (!b2 && !b5 && !b7 && !b9) +
  count (!b3 && !b5 && !b6 && !b8) +
  count (!b4 && !b6 && !b7 && !b9)

def given : Bool → Bool → Bool
  | false, _ => true
  | true, r => r

def guard (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool :=
  given (legal b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) (decide (score b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ≤ 5))

def both : Bool → Bool → Bool
  | false, _ => false
  | true, b => b

def all (f : Bool → Bool) : Bool := both (f false) (f true)

theorem left : ∀ a b : Bool, both a b = true → a = true
  | false, _, h => nomatch h
  | true, _, _ => rfl

theorem right : ∀ a b : Bool, both a b = true → b = true
  | false, _, h => nomatch h
  | true, _, h => h

theorem pick (f : Bool → Bool) (h : all f = true) : ∀ x, f x = true
  | false => left _ _ h
  | true => right _ _ h

def census : Bool :=
  all fun b0 => all fun b1 => all fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10

theorem checked : census = true := rfl

theorem strip : ∀ a b : Bool, given a b = true → a = true → b = true
  | false, _, _, h => nomatch h
  | true, _, h, _ => h

theorem mask_score (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) (h : legal b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 = true) :
    score b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ≤ 5 := by
  have h0 := pick (fun b0 => all fun b1 => all fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) checked b0
  have h1 := pick (fun b1 => all fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h0 b1
  have h2 := pick (fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h1 b2
  have h3 := pick (fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h2 b3
  have h4 := pick (fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h3 b4
  have h5 := pick (fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h4 b5
  have h6 := pick (fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h5 b6
  have h7 := pick (fun b7 => all fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h6 b7
  have h8 := pick (fun b8 => all fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h7 b8
  have h9 := pick (fun b9 => all fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h8 b9
  have h10 := pick (fun b10 => guard b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h9 b10
  exact of_decide_eq_true (strip _ _ h10 h)

theorem hard0 : score true false false false false true false true true false false = 4 := rfl
theorem hard1 : score false true false false false false true false true true false = 4 := rfl
theorem hard2 : score false false true false false true false true false true false = 4 := rfl
theorem hard3 : score false false false true false true true false true false false = 4 := rfl
theorem hard4 : score false false false false true false true true false true false = 4 := rfl
#print axioms mask_score
#print axioms checked
#print axioms hard0
end W113.FiveHardGuard

