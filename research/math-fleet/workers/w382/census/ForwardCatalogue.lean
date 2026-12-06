import ForwardCappedSearch
import Extrema

namespace FourTermInterval.ForwardCatalogue
open FourTermInterval.Capped FourTermInterval.Extrema

/-- A literal binary search tree with sound membership for arbitrary node values. -/
inductive MaskSet where
  | empty
  | node (left : MaskSet) (value : Nat) (right : MaskSet)

def MaskSet.words : MaskSet → List Nat
  | .empty => []
  | .node left value right => left.words ++ value :: right.words

def MaskSet.contains (candidate : Nat) : MaskSet → Bool
  | .empty => false
  | .node left value right =>
    if candidate < value then left.contains candidate
    else if candidate = value then true
    else right.contains candidate

theorem MaskSet.contains_mem (tree : MaskSet) (candidate : Nat)
    (found : tree.contains candidate = true) : candidate ∈ tree.words := by
  induction tree with
  | empty => simp [contains] at found
  | node left value right leftSound rightSound =>
    change candidate ∈ left.words ++ value :: right.words
    simp only [List.mem_append, List.mem_cons]
    simp only [contains] at found
    split at found
    · exact Or.inl (leftSound found)
    · split at found
      · rename_i same
        exact Or.inr (Or.inl same)
      · exact Or.inr (Or.inr (rightSound found))

theorem mask_zero_of_count_zero (selection : Nat → Bool) (start remaining : Nat)
    (empty : count selection start remaining = 0) : mask selection start remaining = 0 := by
  induction remaining generalizing start with
  | zero => rfl
  | succ remaining ih =>
    have tail : count selection (start+1) remaining = 0 := by
      simp only [count] at empty
      omega
    cases chosen : selection start with
    | false => simp [mask, chosen, ih (start+1) tail]
    | true =>
      simp only [count, chosen, if_true] at empty
      omega

/-- Verify that every free completion with the exact requested population is accepted. -/
def classify (cap : Nat → Nat) (accept : Nat → Bool)
    (table : Nat → List (ForwardCapped.Rule width)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | _, _, _, _, code, 0 => accept code
  | 0, _, _, _, _, _+1 => true
  | left+1, point, prior, banned, code, need+1 =>
    decide (cap (left+1) < need+1) ||
      (classify cap accept table left (point+1) prior banned code (need+1) &&
        (banned.testBit point ||
          classify cap accept table left (point+1) (prior ||| 2^point)
            (ForwardCapped.propagate (prior ||| 2^point) (table point) banned)
            (code + 2^point) need))

theorem classify_split {cap : Nat → Nat} {accept : Nat → Bool}
    {table : Nat → List (ForwardCapped.Rule width)}
    {left point prior banned code need : Nat}
    (off : classify cap accept table left (point+1) prior banned code (need+1) = true)
    (on : classify cap accept table left (point+1) (prior ||| 2^point)
      (ForwardCapped.propagate (prior ||| 2^point) (table point) banned)
      (code + 2^point) need = true) :
    classify cap accept table (left+1) point prior banned code (need+1) = true := by
  change (decide (cap (left+1) < need+1) ||
    (classify cap accept table left (point+1) prior banned code (need+1) &&
      (banned.testBit point ||
        classify cap accept table left (point+1) (prior ||| 2^point)
          (ForwardCapped.propagate (prior ||| 2^point) (table point) banned)
          (code + 2^point) need))) = true
  rw [off, on]
  simp

theorem classify_blocked {cap : Nat → Nat} {accept : Nat → Bool}
    {table : Nat → List (ForwardCapped.Rule width)}
    {left point prior banned code need : Nat}
    (blocked : banned.testBit point = true)
    (off : classify cap accept table left (point+1) prior banned code (need+1) = true) :
    classify cap accept table (left+1) point prior banned code (need+1) = true := by
  change (decide (cap (left+1) < need+1) ||
    (classify cap accept table left (point+1) prior banned code (need+1) &&
      (banned.testBit point ||
        classify cap accept table left (point+1) (prior ||| 2^point)
          (ForwardCapped.propagate (prior ||| 2^point) (table point) banned)
          (code + 2^point) need))) = true
  rw [off, blocked]
  simp

theorem complete {cap : Nat → Nat} {accept : Nat → Bool}
    {selection : Nat → Bool} {width : Nat}
    (table : Nat → List (ForwardCapped.Rule width)) (free : Free selection width)
    (bounded : ∀ start length, start+length ≤ width → count selection start length ≤ cap length)
    (remaining start prior banned code need : Nat) (inside : start+remaining ≤ width)
    (past : ∀ point, prior.testBit point = true → selection point = true)
    (empty : ∀ point, banned.testBit point = true → selection point = false)
    (population : need = count selection start remaining)
    (checked : classify cap accept table remaining start prior banned code need = true) :
    accept (code + 2^start * mask selection start remaining) = true := by
  induction remaining generalizing start prior banned code need with
  | zero =>
    have noNeed : need = 0 := by simpa only [count] using population
    simpa only [noNeed, classify, mask, Nat.mul_zero, Nat.add_zero] using checked
  | succ remaining ih =>
    cases need with
    | zero =>
      have noMask := mask_zero_of_count_zero selection start (remaining+1) population.symm
      simpa only [classify, noMask, Nat.mul_zero, Nat.add_zero] using checked
    | succ need =>
      have live : ¬ cap (remaining+1) < need+1 := by
        have capacity := bounded start (remaining+1) inside
        omega
      simp only [classify, live, decide_false, Bool.false_or, Bool.and_eq_true] at checked
      cases chosen : selection start with
      | false =>
        have off := ih (start+1) prior banned code (need+1) (by omega) past empty
          (by simpa [count, chosen] using population) checked.1
        simpa [mask, chosen, Nat.pow_succ, Nat.mul_assoc] using off
      | true =>
        have allowed : banned.testBit start = false := by
          apply Bool.eq_false_iff.mpr
          intro member
          have impossible := empty start member
          rw [chosen] at impossible
          contradiction
        have nextPast : ∀ point, (prior ||| 2^start).testBit point = true →
            selection point = true := by
          intro point member
          rw [Nat.testBit_or, Bool.or_eq_true] at member
          rcases member with previous | added
          · exact past point previous
          · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at added
            have same : point = start := by omega
            simpa only [same] using chosen
        have nextEmpty := ForwardCapped.propagate_sound free nextPast (table start) banned empty
        have nextPopulation : need = count selection (start+1) remaining := by
          simp only [count, chosen, if_true] at population
          omega
        have nextChecked : classify cap accept table remaining (start+1) (prior ||| 2^start)
            (ForwardCapped.propagate (prior ||| 2^start) (table start) banned)
            (code + 2^start) need = true := by
          simpa only [allowed, Bool.false_or] using checked.2
        have on := ih (start+1) (prior ||| 2^start)
          (ForwardCapped.propagate (prior ||| 2^start) (table start) banned)
          (code + 2^start) need (by omega) nextPast nextEmpty nextPopulation nextChecked
        simpa [mask, chosen, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using on

theorem covers {capacities : List Nat} (known : CapsValid capacities)
    {width population : Nat} (table : Nat → List (ForwardCapped.Rule width))
    (catalogue : MaskSet)
    (checked : classify (Capped.bound capacities) (fun word => catalogue.contains word)
      table width 0 0 0 0 population = true)
    {selection : Nat → Bool} (free : Free selection width)
    (size : count selection 0 width = population) :
    mask selection 0 width ∈ catalogue.words := by
  apply catalogue.contains_mem
  have result := complete table free (bound_sound known free) width 0 0 0 0 population
    (by omega) (by simp) (by simp) size.symm checked
  simpa only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] using result

end FourTermInterval.ForwardCatalogue
