import W51WeightedPrefix

/-! Boolean decision diagrams with child references strictly below their
parents. Readout needs only enough fuel to exceed the node number. -/
namespace W51.BooleanPrefixModel
open W51.WeightedPrefix

structure Diagram where
  size : Nat
  width : Nat
  bit : Nat → Nat
  low : Nat → Nat
  high : Nat → Nat
  leaves : 2≤size
  smaller : ∀ n, 2≤n → n<size → low n<n ∧ high n<n

def child (D : Diagram) (n : Nat) (b : Bool) : Nat := if b then D.high n else D.low n

def read (D : Diagram) (word : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | f+1,n => if n<2 then n else read D word f (child D n (word.testBit (D.bit n)))

def value (D : Diagram) (word n : Nat) := read D word D.size n

theorem child_lt (D : Diagram) (n : Nat) (b : Bool) (inner : 2≤n) (valid : n<D.size) :
    child D n b<n := by
  cases b with
  | false => exact (D.smaller n inner valid).1
  | true => exact (D.smaller n inner valid).2

theorem stable (D : Diagram) (word f g n : Nat) (valid : n<D.size) (enough : n<f) (other : n<g) :
    read D word f n=read D word g n := by
  induction f generalizing n g with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      by_cases leaf : n<2
      · simp only [read,if_pos leaf]
      · let c := child D n (word.testBit (D.bit n))
        have below : c<n := child_lt D n _ (by omega) valid
        change (if n<2 then n else read D word f c)=(if n<2 then n else read D word g c)
        rw [if_neg leaf]
        exact ih (g := g) (n := c) (by omega) (by omega) (by omega)

theorem read_bound (D : Diagram) (word f n : Nat) : read D word f n≤1 := by
  induction f generalizing n with
  | zero => decide
  | succ f ih =>
    by_cases leaf : n<2
    · simp only [read,if_pos leaf]
      omega
    · simpa only [read,if_neg leaf] using ih (child D n (word.testBit (D.bit n)))

theorem leaf_value (D : Diagram) (word n : Nat) (leaf : n<2) : value D word n=n := by
  have two := D.leaves
  cases h : D.size with
  | zero => omega
  | succ f => simp only [value,h,read,if_pos leaf]

def lower (n : Nat) := if n=1 then 1 else 0
def upper (n : Nat) := if n=0 then 0 else 1

theorem interval (D : Diagram) (word n : Nat) :
    lower n≤value D word n ∧ value D word n≤upper n := by
  by_cases zero : n=0
  · subst n
    rw [leaf_value D word 0 (by decide)]
    decide
  · by_cases one : n=1
    · subst n
      rw [leaf_value D word 1 (by decide)]
      decide
    · simp only [lower,upper,if_neg zero,if_neg one]
      exact ⟨Nat.zero_le _,read_bound D word D.size n⟩

def advance (D : Diagram) (n bit : Nat) (b : Bool) : Nat :=
  if n<2 then n else if D.bit n=bit then child D n b else n

theorem advance_valid (D : Diagram) (n k : Nat) (b : Bool) (valid : n<D.size) :
    advance D n k b<D.size := by
  by_cases leaf : n<2
  · simpa only [advance,if_pos leaf] using valid
  · by_cases right : D.bit n=k
    · simpa only [advance,if_neg leaf,if_pos right] using
        Nat.lt_trans (child_lt D n b (by omega) valid) valid
    · simpa only [advance,if_neg leaf,if_neg right] using valid

theorem advance_read (D : Diagram) (word n k : Nat) (valid : n<D.size) :
    value D word (advance D n k (word.testBit k))=value D word n := by
  by_cases leaf : n<2
  · simp only [advance,if_pos leaf]
  · by_cases right : D.bit n=k
    · subst k
      let c := child D n (word.testBit (D.bit n))
      have below : c<n := child_lt D n _ (by omega) valid
      have step (f : Nat) : read D word (f+1) n=read D word f c := by
        simp only [read,if_neg leaf,c]
      change read D word D.size (advance D n (D.bit n) (word.testBit (D.bit n)))=read D word D.size n
      rw [advance,if_neg leaf,if_pos rfl]
      cases h : D.size with
      | zero => omega
      | succ f =>
        exact (stable D word (f+1) f c (by omega) (by omega) (by omega)).trans (step f).symm
    · simp only [advance,if_neg leaf,if_neg right]

def model (D : Diagram) : Model where
  size := D.size
  root := 0
  extra := D.width+2-7
  a := 0
  b := 0
  value := value D
  lower := lower
  upper := upper
  advance := advance D
  root_inside := by have := D.leaves; omega
  value_range := fun word n _ => interval D word n
  advance_inside := advance_valid D
  advance_value := advance_read D

#print axioms child_lt
#print axioms stable
#print axioms read_bound
#print axioms leaf_value
#print axioms interval
#print axioms advance_valid
#print axioms advance_read
#print axioms model
end W51.BooleanPrefixModel
