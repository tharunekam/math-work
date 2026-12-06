import SuffixCapacity

namespace Erdos142Interval90.SuffixSearch.LocalTrace
open FourTermInterval FourTermInterval.GroupedMask

def erase (s : Nat → Bool) (point i : Nat) : Bool := if i = point then false else s i

theorem erase_count (s : Nat → Bool) (point start length : Nat) :
    count s start length ≤ count (erase s point) start length + 1 := by
  induction length generalizing start with
  | zero => simp [count]
  | succ n ih =>
    by_cases head : start = point
    · have tail : count (erase s point) (start+1) n = count s (start+1) n := by
        apply count_agree
        intro i lo _
        simp only [erase, if_neg (by omega : i ≠ point)]
      have off : erase s point start = false := by simp only [erase,if_pos head]
      cases chosen : s start <;> simp [count,chosen,off,tail] <;> omega
    · have same : erase s point start = s start := by simp only [erase,if_neg head]
      have later := ih (start+1)
      cases chosen : s start <;> simp [count,same,chosen] <;> omega

/-- An admissible bound on all other sites costs one unit when a single
physical site is restored. -/
theorem by_single {word point b : Nat} (child : Local 23 (word ^^^ 2^point) b) :
    Local 23 word (b+1) := by
  intro s free supported
  have sub (i : Nat) (on : erase s point i = true) : s i = true := by
    by_cases same : i = point
    · exact False.elim (Bool.noConfusion (show false = true by simpa only [erase,if_pos same] using on))
    · simpa only [erase,if_neg same] using on
  have legal : Free (erase s point) 23 := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos room (sub _ p0) (sub _ p1) (sub _ p2) (sub _ p3)
  have cover (i : Nat) (inside : i < 23) (on : erase s point i = true) :
      (word ^^^ 2^point).testBit i = true := by
    have different : point ≠ i := by
      intro eq
      subst point
      simp [erase] at on
    rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne different,supported i inside (sub i on)]
    decide
  exact Nat.le_trans (erase_count s point 0 23) (Nat.add_le_add_right (child _ legal cover) 1)

inductive Rule where
  | population
  | single (point child : Nat)
  | progression (start step zero one two three : Nat)
deriving Inhabited

structure Entry where
  word : Nat
  bound : Nat
  rule : Rule
deriving Inhabited

abbrev Earlier (table : Nat → Entry) (parent child word limit : Nat) : Prop :=
  child < parent ∧ (table child).word = word ∧ (table child).bound ≤ limit

def validAt (table : Nat → Entry) (i : Nat) : Bool :=
  let row := table i
  match row.rule with
  | .population => decide (simpleCap row.word ≤ row.bound)
  | .single p k => decide (k < i ∧ (table k).word = row.word ^^^ 2^p ∧ (table k).bound+1 ≤ row.bound)
  | .progression a d z o t h =>
    decide (0 < d ∧ a+3*d < 23 ∧
      Earlier table i z (row.word ^^^ 2^a) row.bound ∧
      Earlier table i o (row.word ^^^ 2^(a+d)) row.bound ∧
      Earlier table i t (row.word ^^^ 2^(a+2*d)) row.bound ∧
      Earlier table i h (row.word ^^^ 2^(a+3*d)) row.bound)

/-- A finite collection of demand-specific upper bounds may share all its
smaller deletion cases. Every reference points strictly earlier in the array. -/
theorem sound (table : Nat → Entry) (length : Nat)
    (interval : ∀ s : Nat → Bool, Free s 23 → count s 0 23 ≤ 14)
    (checked : ∀ i, i < length → validAt table i = true)
    (i : Nat) (inside : i < length) : Local 23 (table i).word (table i).bound := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have cert := checked i inside
    cases branch : (table i).rule with
    | population =>
      have le : simpleCap (table i).word ≤ (table i).bound :=
        of_decide_eq_true (by simpa only [validAt,branch] using cert)
      intro s free supported
      exact Nat.le_trans (refined_local interval 0 _ s free supported) le
    | single p k =>
      have facts : k < i ∧ (table k).word = (table i).word ^^^ 2^p ∧ (table k).bound+1 ≤ (table i).bound :=
        of_decide_eq_true (by simpa only [validAt,branch] using cert)
      have prior := ih k facts.1 (Nat.lt_trans facts.1 inside)
      rw [facts.2.1] at prior
      intro s free supported
      exact Nat.le_trans (by_single prior s free supported) facts.2.2
    | progression a d z o t h =>
      have facts : 0 < d ∧ a+3*d < 23 ∧
          Earlier table i z ((table i).word ^^^ 2^a) (table i).bound ∧
          Earlier table i o ((table i).word ^^^ 2^(a+d)) (table i).bound ∧
          Earlier table i t ((table i).word ^^^ 2^(a+2*d)) (table i).bound ∧
          Earlier table i h ((table i).word ^^^ 2^(a+3*d)) (table i).bound :=
        of_decide_eq_true (by simpa only [validAt,branch] using cert)
      obtain ⟨pos,room,zero,one,two,three⟩ := facts
      have child {k word : Nat} (ref : Earlier table i k word (table i).bound) :
          Local 23 word (table i).bound := by
        have prior := ih k ref.1 (Nat.lt_trans ref.1 inside)
        rw [ref.2.1] at prior
        intro s free supported
        exact Nat.le_trans (prior s free supported) ref.2.2
      exact by_progression pos room (child zero) (child one) (child two) (child three)

end Erdos142Interval90.SuffixSearch.LocalTrace
