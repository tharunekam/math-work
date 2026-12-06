import MaskCapacity
import WindowBound90

namespace FourTermInterval.GroupedMask
open FourTermInterval.MaskCapacity

/-- The natural-number mask of a block in the physical interval. -/
def block (word start length : Nat) := (word >>> start) % 2^length

/-- An upper bound for the free selections supported on one given physical mask. -/
def Local (width word b : Nat) : Prop := ∀ selection : Nat → Bool, Free selection width →
  (∀ i < width, selection i = true → word.testBit i = true) → count selection 0 width ≤ b

/-- A table may be applied to shorter blocks by setting the additional sites to false. -/
def Oracle (width : Nat) (cap : Nat → Nat) : Prop :=
  ∀ word, word < 2^width → ∀ selection : Nat → Bool, Free selection width →
    (∀ i < width, selection i = true → word.testBit i = true) →
    count selection 0 width ≤ cap word

theorem from_checked {width : Nat} {cap reason : Nat → Nat}
    (checks : ∀ word, word < 2^width → valid width cap reason word = true) : Oracle width cap :=
  fun word inRange selection free supported => sound checks word inRange selection free supported

private theorem count_agree {s t : Nat → Bool} (start length : Nat)
    (agree : ∀ i, start ≤ i → i < start+length → s i = t i) :
    count s start length = count t start length := by
  induction length generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    rw [agree start (by omega) (by omega), ih (start+1) (fun i lo hi => agree i (by omega) (by omega))]

theorem block_of_local {width board start length word b : Nat} {s : Nat → Bool}
    (localBound : Local width (block word start length) b) (free : Free s board) (inside : start+length ≤ board)
    (small : length ≤ width)
    (supported : ∀ i, start ≤ i → i < start+length → s i = true → word.testBit i = true) :
    count s start length ≤ b := by
  let t : Nat → Bool := fun i => decide (i < length) && s (start+i)
  have legal : Free t width := by
    intro a d positive _ p0 p1 p2 p3
    simp only [t,Bool.and_eq_true,decide_eq_true_eq] at p0 p1 p2 p3
    exact free (start+a) d positive (by omega) p0.2
      (by simpa only [Nat.add_assoc] using p1.2)
      (by simpa only [Nat.add_assoc] using p2.2)
      (by simpa only [Nat.add_assoc] using p3.2)
  have available (i : Nat) (_ : i < width) (selected : t i = true) :
      (block word start length).testBit i = true := by
    simp only [t,Bool.and_eq_true,decide_eq_true_eq] at selected
    simpa only [block,Nat.testBit_mod_two_pow,decide_eq_true selected.1,
      Bool.true_and,Nat.testBit_shiftRight] using
      (supported (start+i) (by omega) (by omega) selected.2)
  have bound := localBound t legal available
  have same : count t 0 length = count s start length := by
    calc
      count t 0 length = count (fun i => s (start+i)) 0 length := by
        apply count_agree
        intro i _ h
        have within : i < length := by omega
        simp [t,within]
      _ = count s start length := by simp only [count_translate,Nat.add_zero]
  have split := count_append t 0 length (width-length)
  rw [show length+(width-length)=width by omega, Nat.zero_add] at split
  omega

theorem block_upper {width board start length word : Nat} {cap : Nat → Nat} {s : Nat → Bool}
    (oracle : Oracle width cap) (free : Free s board) (inside : start+length ≤ board)
    (small : length ≤ width)
    (supported : ∀ i, start ≤ i → i < start+length → s i = true → word.testBit i = true) :
    count s start length ≤ cap (block word start length) := by
  have inRange : block word start length < 2^width :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2) _))
      (Nat.pow_le_pow_right Nat.zero_lt_two small)
  exact block_of_local (oracle _ inRange) free inside small supported

theorem by_population {n m b : Nat} (size : count m.testBit 0 n ≤ b) : Local n m b := by
  intro s _ supported
  exact Nat.le_trans (count_le_on 0 n (fun i _ within => supported i (by omega))) size

theorem by_progression {n m b a d : Nat} (positive : 0 < d) (inside : a+3*d < n)
    (zero : Local n (m ^^^ 2^a) b) (one : Local n (m ^^^ 2^(a+d)) b)
    (two : Local n (m ^^^ 2^(a+2*d)) b) (three : Local n (m ^^^ 2^(a+3*d)) b) :
    Local n m b := by
  intro s free supported
  have missing (j : Nat) (absent : s j = false) (child : Local n (m ^^^ 2^j) b) :
      count s 0 n ≤ b := by
    apply child s free
    intro i hi on
    have different : j ≠ i := by
      intro same
      subst i
      rw [absent] at on
      contradiction
    rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne different, supported i hi on]
    decide
  by_cases p0 : s a = true
  · by_cases p1 : s (a+d) = true
    · by_cases p2 : s (a+2*d) = true
      · exact missing _ (Bool.eq_false_iff.mpr (free a d positive inside p0 p1 p2)) three
      · exact missing _ (Bool.eq_false_iff.mpr p2) two
    · exact missing _ (Bool.eq_false_iff.mpr p1) one
  · exact missing _ (Bool.eq_false_iff.mpr p0) zero

def cost (cap : Nat → Nat) (word : Nat) (start : Nat) : List Nat → Nat
  | [] => 0
  | w::ws => cap (block word start w) + cost cap word (start+w) ws

theorem partition_upper {width board word : Nat} {cap : Nat → Nat} {s : Nat → Bool}
    (oracle : Oracle width cap) (free : Free s board) (parts : List Nat) (start : Nat)
    (small : ∀ w ∈ parts, w ≤ width) (room : start+parts.sum ≤ board)
    (supported : ∀ i, start ≤ i → i < start+parts.sum → s i = true → word.testBit i = true) :
    count s start parts.sum ≤ cost cap word start parts := by
  induction parts generalizing start with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
    have limit : start+w+ws.sum ≤ board := by simpa only [List.sum_cons,Nat.add_assoc] using room
    have head := block_upper (start:=start) (length:=w) (word:=word) oracle free
      (by omega) (small w List.mem_cons_self)
      (fun i lo hi on => supported i lo (by simp only [List.sum_cons]; omega) on)
    have tail := ih (start+w) (fun n hn => small n (List.mem_cons_of_mem _ hn)) limit
      (fun i lo hi on => supported i (by omega) (by simpa only [List.sum_cons,Nat.add_assoc] using hi) on)
    simpa only [List.sum_cons,count_append,cost] using Nat.add_le_add head tail

end FourTermInterval.GroupedMask
