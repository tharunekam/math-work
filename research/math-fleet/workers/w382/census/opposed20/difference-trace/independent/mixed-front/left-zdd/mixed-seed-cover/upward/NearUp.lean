import PositivePhysical
import RowMixedFront

namespace FourTermInterval.NearUp
open FourTermInterval.PositivePhysical (Reaches)
open Erdos142Interval90.PhysicalMaskedDecision (availableWord available_on)
open Erdos142Interval90.WholeRight (Safe)
open Erdos142Interval90.MixedFront (rowExcluded row_excluded_sound)

def erase (m j : Nat) : Nat := if m.testBit j then m &&& ((2^22-1) ^^^ 2^j) else m

private theorem erase_le (m j : Nat) : erase m j ≤ m := by
  cases h : m.testBit j <;> simp [erase,h,Nat.and_le_left]

private theorem erase_bit (m j i : Nat) (inside : i < 22) :
    (erase m j).testBit i = (m.testBit i && decide (j ≠ i)) := by
  by_cases eq : j = i
  · subst i
    cases h : m.testBit j <;> simp [erase,h,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,inside]
  · cases h : m.testBit j <;> simp [erase,h,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,inside,eq]

def steps (g : Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => true
  | j+1 => (!m.testBit j || !g (erase m j)) && steps g m j

def cell (g : Nat → Bool) (m : Nat) : Bool := g m || steps g m 22

private theorem step_sound (g : Nat → Bool) (m j n : Nat) (inside : j < n)
    (all : steps g m n = true) (negative : g m = false) : g (erase m j) = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp all
    by_cases eq : j = n
    · subst j
      cases h : m.testBit n with
      | false => simpa [erase,h] using negative
      | true => simpa [h] using both.1
    · exact ih (by omega) both.2

def shrink (p a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => let before := shrink p a n
           if p.testBit n then before else erase before n

private theorem shrink_le (p a n : Nat) : shrink p a n ≤ a := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases h : p.testBit n with
    | false => simpa only [shrink,h,if_false] using (erase_le (shrink p a n) n).trans ih
    | true => simpa only [shrink,h,if_true] using ih

private theorem shrink_bit (p a i n : Nat) (inside : i < 22) :
    (shrink p a n).testBit i = (a.testBit i && (decide (n ≤ i) || p.testBit i)) := by
  induction n with
  | zero => simp [shrink]
  | succ n ih =>
    by_cases same : n = i
    · subst n
      cases s : p.testBit i <;> simp [shrink,s,erase_bit _ _ _ inside,ih]
    · have stays : (n+1 ≤ i) ↔ (n ≤ i) := by omega
      cases s : p.testBit n <;> simp [shrink,s,erase_bit _ _ _ inside,ih,same,stays]

private theorem shrink_eq {p a : Nat} (short : p < 2^22) (bounded : a < 2^22)
    (subset : ∀ i, i < 22 → p.testBit i = true → a.testBit i = true) :
    shrink p a 22 = p := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < 22
  · rw [shrink_bit _ _ _ _ inside]
    have off : ¬22 ≤ i := by omega
    cases h : p.testBit i with
    | false => simp [off]
    | true => simp [off,subset i inside h]
  · have bigger : 2^22 ≤ 2^i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have zero1 := Nat.testBit_lt_two_pow ((lt_of_le_of_lt (shrink_le p a 22) bounded).trans_le bigger)
    have zero2 := Nat.testBit_lt_two_pow (short.trans_le bigger)
    rw [zero1,zero2]

private theorem shrink_negative (g : Nat → Bool) (checked : ∀ m, m < 2^22 → cell g m = true)
    (p a : Nat) (bound : a < 2^22) (neg : g a = false) (n : Nat) (within : n ≤ 22) :
    g (shrink p a n) = false := by
  induction n with
  | zero => exact neg
  | succ n ih =>
    have prior := ih (by omega)
    have allowed := checked (shrink p a n) (lt_of_le_of_lt (shrink_le p a n) bound)
    have all : steps g (shrink p a n) 22 = true := by simpa [cell,prior] using allowed
    cases h : p.testBit n with
    | false => simpa only [shrink,h,if_false] using step_sound g (shrink p a n) n 22 (by omega) all prior
    | true => simpa only [shrink,h,if_true] using prior

theorem contained {g : Nat → Bool} (checked : ∀ m, m < 2^22 → cell g m = true)
    (positives : Positive22.all g = true) {p a : Nat} (listed : Positive22.member p = true)
    (bounded : a < 2^22) (subset : ∀ i, i < 22 → p.testBit i = true → a.testBit i = true) :
    g a = true := by
  have short : p < 2^22 := of_decide_eq_true ((Bool.and_eq_true_iff.mp listed).1)
  cases h : g a with
  | true => rfl
  | false =>
    have neg := shrink_negative g checked p a bounded h 22 (by decide)
    rw [shrink_eq short bounded subset,Positive22.all_members g positives listed] at neg
    contradiction

def availableNear (left : Nat) : Nat := ((availableWord left 0) >>> 45) % 2^22

def fast (g : Nat → Bool) (cap : Nat → Nat) (left : Nat) : Bool :=
  !g (availableNear left) || rowExcluded cap left

theorem fast_sound {g : Nat → Bool} (checked : ∀ m, m < 2^22 → cell g m = true)
    (positives : Positive22.all g = true) {cap : Nat → Nat} (oracle : GroupedMask.Oracle 23 cap)
    {left : Nat} (closed : fast g cap left = true)
    (coverage : ∀ s, Free s 90 → 20 ≤ count s 45 45 → ∃ p, Reaches s p) : Safe left := by
  rcases Bool.or_eq_true.mp closed with none | row
  · intro s free held
    by_contra! many
    obtain ⟨p,listed,chosen⟩ := coverage s free (by omega)
    have yes := contained checked positives listed
      (a := availableNear left) (Nat.mod_lt _ (by decide)) (by
        intro j inside bit
        have allowed := available_on free held (by simp) (by omega : 45+j < 90) (chosen j inside bit)
        simpa [availableNear,Nat.testBit_mod_two_pow,inside,Nat.testBit_shiftRight] using allowed)
    simp [yes] at none
  · exact row_excluded_sound oracle row coverage

#print axioms contained
#print axioms fast_sound
end FourTermInterval.NearUp
