prelude
import Init.Core
import Init.Data.Nat.Basic
import Init.Data.List.Basic

namespace W113.HardOccupancy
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

def given : Bool → Bool → Bool
  | false, _ => true
  | true, r => r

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

theorem strip : ∀ a b : Bool, given a b = true → a = true → b = true
  | false, _, _, h => nomatch h
  | true, _, h, _ => h

inductive Family where
  | none
  | one
  | adjacent
  | opposite
  | consecutive
  | spread
  | four
  | five

def exact417 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool := (b0 && !b1 && !b2 && !b3 && !b4 && b5 && !b6 && b7 && b8 && !b9 && !b10)
def exact834 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool := (!b0 && b1 && !b2 && !b3 && !b4 && !b5 && b6 && !b7 && b8 && b9 && !b10)
def exact676 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool := (!b0 && !b1 && b2 && !b3 && !b4 && b5 && !b6 && b7 && !b8 && b9 && !b10)
def exact360 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool := (!b0 && !b1 && !b2 && b3 && !b4 && b5 && b6 && !b7 && b8 && !b9 && !b10)
def exact720 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool := (!b0 && !b1 && !b2 && !b3 && b4 && !b5 && b6 && b7 && !b8 && b9 && !b10)

def maximum : Family → Nat
  | .none => 10
  | .one => 11
  | .adjacent => 12
  | .opposite => 14
  | .consecutive => 15
  | .spread => 18
  | .four => 22
  | .five => 5

def allowed (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Family → Bool
  | .none => !(exact417 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact834 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact676 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact360 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact720 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .one => !(exact834 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact676 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact360 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact720 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .adjacent => !(exact676 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact360 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact720 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .opposite => !(exact834 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact360 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact720 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .consecutive => !(exact360 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact720 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .spread => !(exact676 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) && !(exact720 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .four => !(exact720 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .five => true

def score (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Family → Nat
  | .none => 3 * count b0 + 3 * count b1 + 3 * count b2 + 3 * count b3 + 3 * count b4 + 2 * count b5 + 2 * count b6 + 2 * count b7 + 2 * count b8 + 2 * count b9 + 4 * count b10
  | .one => 4 * count b0 + 3 * count b1 + 3 * count b2 + 3 * count b3 + 3 * count b4 + count b5 + 2 * count b6 + 3 * count b7 + 3 * count b8 + 2 * count b9 + 4 * count b10 + count (!b0 && !b5 && !b7 && !b8)
  | .adjacent => 4 * count b0 + 4 * count b1 + 3 * count b2 + 3 * count b3 + 3 * count b4 + count b5 + count b6 + 3 * count b7 + 4 * count b8 + 3 * count b9 + 4 * count b10 + count (!b0 && !b5 && !b7 && !b8) + count (!b1 && !b6 && !b8 && !b9)
  | .opposite => 5 * count b0 + 3 * count b1 + 5 * count b2 + 3 * count b3 + 3 * count b4 + 2 * count b5 + 2 * count b6 + 2 * count b7 + 4 * count b8 + 4 * count b9 + 4 * count b10 + 2 * count (!b0 && !b5 && !b7 && !b8) + 2 * count (!b2 && !b5 && !b7 && !b9)
  | .consecutive => 5 * count b0 + 4 * count b1 + 5 * count b2 + 3 * count b3 + 3 * count b4 + 2 * count b5 + count b6 + 2 * count b7 + 5 * count b8 + 5 * count b9 + 4 * count b10 + 2 * count (!b0 && !b5 && !b7 && !b8) + count (!b1 && !b6 && !b8 && !b9) + 2 * count (!b2 && !b5 && !b7 && !b9)
  | .spread => 5 * count b0 + 5 * count b1 + 3 * count b2 + 7 * count b3 + 3 * count b4 + 4 * count b5 + 4 * count b6 + 4 * count b7 + 2 * count b8 + 4 * count b9 + 4 * count b10 + 2 * count (!b0 && !b5 && !b7 && !b8) + 2 * count (!b1 && !b6 && !b8 && !b9) + 4 * count (!b3 && !b5 && !b6 && !b8)
  | .four => 7 * count b0 + 5 * count b1 + 5 * count b2 + 7 * count b3 + 3 * count b4 + 4 * count b5 + 4 * count b6 + 4 * count b7 + 4 * count b8 + 6 * count b9 + 4 * count b10 + 4 * count (!b0 && !b5 && !b7 && !b8) + 2 * count (!b1 && !b6 && !b8 && !b9) + 2 * count (!b2 && !b5 && !b7 && !b9) + 4 * count (!b3 && !b5 && !b6 && !b8)
  | .five => count b0 + count b1 + count b2 + count b3 + count b4 + count b5 + count b6 + count b7 + count b8 + count b9 + count (!b0 && !b5 && !b7 && !b8) + count (!b1 && !b6 && !b8 && !b9) + count (!b2 && !b5 && !b7 && !b9) + count (!b3 && !b5 && !b6 && !b8) + count (!b4 && !b6 && !b7 && !b9)

def deficit (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Family → Nat
  | .none => 0
  | .one => 0
  | .adjacent => 0
  | .opposite => count (exact417 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + count (exact676 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .consecutive => count (exact417 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + count (exact676 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .spread => 3 * count (exact417 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + 3 * count (exact834 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + count (exact360 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .four => 3 * count (exact417 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + 3 * count (exact834 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + 3 * count (exact676 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + 3 * count (exact360 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)
  | .five => count (exact417 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + count (exact834 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + count (exact676 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + count (exact360 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) + count (exact720 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)

def guard (f : Family) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool :=
  given (legal b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) (given (allowed b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 f) (decide (score b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 f + deficit b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 f ≤ maximum f)))

def census (f : Family) : Bool :=
  all fun b0 => all fun b1 => all fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10

theorem checked : (f : Family) → census f = true
  | .none => rfl
  | .one => rfl
  | .adjacent => rfl
  | .opposite => rfl
  | .consecutive => rfl
  | .spread => rfl
  | .four => rfl
  | .five => rfl

theorem local_score (f : Family) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) (h : legal b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 = true) (a : allowed b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 f = true) :
    score b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 f + deficit b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 f ≤ maximum f := by
  have h0 := pick (fun b0 => all fun b1 => all fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) (checked f) b0
  have h1 := pick (fun b1 => all fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h0 b1
  have h2 := pick (fun b2 => all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h1 b2
  have h3 := pick (fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h2 b3
  have h4 := pick (fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h3 b4
  have h5 := pick (fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h4 b5
  have h6 := pick (fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h5 b6
  have h7 := pick (fun b7 => all fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h6 b7
  have h8 := pick (fun b8 => all fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h7 b8
  have h9 := pick (fun b9 => all fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h8 b9
  have h10 := pick (fun b10 => guard f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) h9 b10
  exact of_decide_eq_true (strip _ _ (strip _ _ h10 h) a)

structure Profile where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool

def valid (f : Family) (p : Profile) : Prop := legal p.b0 p.b1 p.b2 p.b3 p.b4 p.b5 p.b6 p.b7 p.b8 p.b9 p.b10 = true ∧ allowed p.b0 p.b1 p.b2 p.b3 p.b4 p.b5 p.b6 p.b7 p.b8 p.b9 p.b10 f = true
def contribution (f : Family) (p : Profile) : Nat := score p.b0 p.b1 p.b2 p.b3 p.b4 p.b5 p.b6 p.b7 p.b8 p.b9 p.b10 f + deficit p.b0 p.b1 p.b2 p.b3 p.b4 p.b5 p.b6 p.b7 p.b8 p.b9 p.b10 f
def total (f : Family) : List Profile → Nat
  | [] => 0
  | p :: rest => total f rest + contribution f p

theorem aggregate (f : Family) (xs : List Profile) (ok : ∀ p, List.Mem p xs → valid f p) :
    total f xs ≤ maximum f * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    have hp := ok p (.head rest)
    have ht := ih (fun q hq => ok q (.tail p hq))
    have bound : contribution f p ≤ maximum f := local_score f _ _ _ _ _ _ _ _ _ _ _ hp.1 hp.2
    simpa only [total, List.length_cons, Nat.mul_succ] using (Nat.add_le_add ht bound)

#print axioms checked
#print axioms local_score
#print axioms aggregate
end W113.HardOccupancy
