import W51WallFiveMinimum

/-! The complete shortest synchronizing language at inverse depth five.
All sixteen words consist of the same first fifteen bits followed by
four arbitrary bits. Twelve fixed stacks suffice to rule out every
other length-nineteen word. The first eighteen bits are evaluated in
262144 parallel lanes, once for each possible last bit. -/
namespace W51.WallFiveLanguage

open W51.WallCascade W51.WallFiveMinimum W51.BitParallel

def start := [false,true,false,true,false,true,false,true,true,false,false,true,true,false,true]
def needle : Nat := 22954
def seeds := [714,136,277,89,324,326,37,20,101,69,22]

private def literalPlane (j : Nat) :=
  if needle.testBit j then inputPlane 18 j else mask 18 ^^^ inputPlane 18 j

def matches : Nat → Nat
  | 0 => mask 18
  | j+1 => matches j &&& literalPlane j

private theorem literal_sound (i j : Nat) (hi : i<2^18) (bit : (literalPlane j).testBit i=true) :
    i.testBit j=needle.testBit j := by
  cases a : needle.testBit j <;> cases b : i.testBit j <;>
    simp_all [literalPlane,Nat.testBit_xor,mask_value 18 i hi,variable_value 18 j i hi]

private theorem prefix_sound (n i : Nat) (hi : i<2^18) (bit : (matches n).testBit i=true) :
    ∀ j, j<n → i.testBit j=needle.testBit j := by
  induction n with
  | zero => intro j small; omega
  | succ n ih =>
    rw [matches,Nat.testBit_and] at bit
    have parts := Bool.and_eq_true_iff.mp bit
    intro j small
    by_cases here : j=n
    · subst j; exact literal_sound i n hi parts.2
    · exact ih parts.1 j (by omega)

def endRows (b : Bool) (z : Nat) := pDispatch (images z) (liftBit b)
def checkRows (b : Bool) : List Nat → Nat
  | [] => 0
  | x::xs => distance (endRows b 0) (endRows b x) ||| checkRows b xs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded (b : Bool) : checkRows b seeds=mask 18 ^^^ matches 15 := by
  cases b <;> decide +kernel

private theorem quiet (i : Nat) (b : Bool) (xs : List Nat)
    (eq : ∀ z, project i (endRows b 0)=project i (endRows b z)) :
    (checkRows b xs).testBit i=false := by
  induction xs with
  | nil => simp [checkRows]
  | cons z xs ih => rw [checkRows,Nat.testBit_or,zero_of_equal _ _ _ (eq z),ih] <;> rfl

theorem only_prefix (front : List Bool) (last : Bool) (len : front.length=18) (reset : Resets (front++[last])) :
    ∀ j, j<15 → front.getD j false=needle.testBit j := by
  let i := encoding front
  have hi := encoding_bound front
  have e (z : Nat) : project i (endRows last 0)=project i (endRows last z) := by
    rw [endRows,endRows,final_input front len,final_input front len]
    exact reset _ _ (initial_length 0) (initial_length z)
  have disappeared := quiet i last seeds e
  rw [excluded,Nat.testBit_xor,mask_value 18 i hi] at disappeared
  have admits : (matches 15).testBit i=true := by
    cases v : (matches 15).testBit i with
    | false => rw [v] at disappeared; contradiction
    | true => rfl
  intro j hj
  exact (encoding_bit front j (by omega)).symm.trans (prefix_sound 15 i hi admits j hj)

private def zeroStack : List Pair := List.replicate 5 (false,false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem four_endings : ∀ a b c d : Bool, ∀ s t u v w : Pair,
    run (start++[a,b,c,d]) [s,t,u,v,w]=run (start++[a,b,c,d]) zeroStack := by decide +kernel

private theorem collapses (a b c d : Bool) (s : List Pair) (size : s.length=5) :
    run (start++[a,b,c,d]) s=run (start++[a,b,c,d]) zeroStack := by
  cases s with
  | nil => contradiction
  | cons v vs =>
    cases vs with
    | nil => contradiction
    | cons w ws =>
      cases ws with
      | nil => contradiction
      | cons x xs =>
        cases xs with
        | nil => contradiction
        | cons y ys =>
          cases ys with
          | nil => contradiction
          | cons z zs =>
            cases zs with
            | nil => exact four_endings a b c d v w x y z
            | cons h t => simp at size

theorem every_ending (a b c d : Bool) : Resets (start++[a,b,c,d]) := by
  intro x y hx hy
  exact (collapses a b c d x hx).trans (collapses a b c d y hy).symm

private theorem start_bits : ∀ j : Fin 15, start.getD j.val false=needle.testBit j.val := by decide +kernel

private theorem equal_of_values (xs ys : List Bool) (len : xs.length=ys.length)
    (eq : ∀ j, j<xs.length → xs.getD j false=ys.getD j false) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have h : x=y := eq 0 (by simp)
      rw [h]
      apply congrArg (List.cons y)
      have length_eq : xs.length+1=ys.length+1 := len
      apply ih (by omega)
      intro i inside
      exact eq (i+1) (by change i+1<xs.length+1; omega)

/-- Exactly fifteen prescribed inputs; every choice of the final four works. -/
theorem classified (p : List Bool) (a b c d : Bool) (size : p.length=15) :
    Resets (p++[a,b,c,d]) ↔ p=start := by
  constructor
  · intro reset
    have n : (p++[a,b,c]).length=18 := by simp [size]
    have h := only_prefix (p++[a,b,c]) d n (by simpa only [List.append_assoc] using reset)
    apply equal_of_values p start (by simpa only [size] using (show 15=start.length by rfl))
    intro j hj
    have ij : j<15 := by omega
    have value := h j ij
    have source : (p++[a,b,c]).getD j false=p.getD j false := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hj]
    rw [source] at value
    exact value.trans (start_bits ⟨j,ij⟩).symm
  · rintro rfl
    exact every_ending a b c d

#print axioms excluded
#print axioms only_prefix
#print axioms every_ending
#print axioms classified
end W51.WallFiveLanguage
