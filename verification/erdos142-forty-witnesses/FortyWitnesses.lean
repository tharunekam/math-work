import Init

namespace Erdos142Interval90.FortyWitnesses
/-- No nonconstant four-term progression of chosen indices in the half-open interval. -/
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

/-- Bit i is set exactly when the progression starting at i is present. -/
def starts (word d : Nat) : Nat :=
  ((word &&& (word >>> d)) &&& (word >>> (2*d))) &&& (word >>> (3*d))

def valid (left right word : Nat) : Bool :=
  decide (word < 2^90 ∧ count word.testBit 0 45 = left ∧ count word.testBit 45 45 = right) &&
    (List.range' 1 29).all (fun d => starts word d == 0)

theorem sound {left right word : Nat} (checked : valid left right word = true) :
    word < 2^90 ∧ count word.testBit 0 45 = left ∧ count word.testBit 45 45 = right ∧
    Free word.testBit 90 := by
  obtain ⟨sizes,rows⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨within,leftEq,rightEq⟩ := of_decide_eq_true sizes
  refine ⟨within,leftEq,rightEq,?_⟩
  intro a d positive inside first second third fourth
  have member : d ∈ List.range' 1 29 := List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have empty : starts word d = 0 := beq_iff_eq.mp (List.all_eq_true.mp rows d member)
  have rightShift (t : Nat) : (word >>> t).testBit a = word.testBit (a+t) := by
    simp only [Nat.testBit_shiftRight,Nat.add_comm]
  have present : (starts word d).testBit a = true := by
    simp only [starts,Nat.testBit_and,rightShift,first,second,third,fourth,Bool.and_self]
  rw [empty] at present
  simp at present

theorem each {left right : Nat} {words : List Nat} (all : words.all (valid left right) = true) :
    ∀ w ∈ words, w < 2^90 ∧ count w.testBit 0 45 = left ∧ count w.testBit 45 45 = right ∧
      Free w.testBit 90 := fun w h => sound (List.all_eq_true.mp all w h)


/-- A linear check of strict increase from a given lower bound. -/
def increasingFrom (lower : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (lower < x) && increasingFrom x xs

theorem nodup_of_increasingFrom {lower : Nat} {xs : List Nat}
    (h : increasingFrom lower xs = true) : xs.Nodup := by
  suffices ∀ (ys : List Nat) (b : Nat), increasingFrom b ys = true →
      (∀ w ∈ ys, b < w) ∧ ys.Nodup from (this xs lower h).2
  intro ys
  induction ys with
  | nil => simp
  | cons x ys ih =>
    intro b h
    obtain ⟨ltx, tail⟩ := Bool.and_eq_true_iff.mp h
    have hbx : b < x := of_decide_eq_true ltx
    obtain ⟨bound, unique⟩ := ih x tail
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl x) (bound x hx), unique⟩⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hbx
    · exact Nat.lt_trans hbx (bound w hw)


theorem all_append_of_true {α : Type} {predicate : α → Bool} {xs ys : List α}
    (hx : xs.all predicate = true) (hy : ys.all predicate = true) :
    (xs ++ ys).all predicate = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

#print axioms sound
#print axioms each
end Erdos142Interval90.FortyWitnesses
