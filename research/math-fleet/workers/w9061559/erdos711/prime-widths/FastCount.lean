prelude
import HallDag
import PrimeBitSlots

namespace PrimeWidth.FastCount

open PrimeWidth.Hall PrimeWidth.BitSlots

/-- Count up to a fuel limit by clearing a set bit each iteration. -/
def count : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n=0 then 0 else count k (n &&& (n-1)) + 1

private theorem remove_lt (w n : Nat) (hn : n<2^w) (hpos : n≠0) :
    size w (n &&& (n-1)) < size w n := by
  let t := n &&& (n-1)
  have shrink : t < n := by
    have le : t ≤ n-1 := Nat.and_le_right
    omega
  have eqFilter : (slots w n).filter (t.testBit ·) = slots w t := by
    simp only [slots, List.filter_filter]
    apply List.filter_congr
    intro i _
    change ((n &&& (n-1)).testBit i && n.testBit i) = (n &&& (n-1)).testBit i
    rw [Nat.testBit_and]
    cases n.testBit i <;> simp
  have sub : (slots w t).Sublist (slots w n) := by
    rw [← eqFilter]
    exact List.filter_sublist
  have unequal : slots w t ≠ slots w n := by
    obtain ⟨i, diff⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_lt shrink)
    have bit : n.testBit i = true := by
      cases h : n.testBit i with
      | true => rfl
      | false => exact (diff (by simp [t,Nat.testBit_and,h])).elim
    have low : i < w := by
      apply Nat.lt_of_not_ge
      intro far
      have a := Nat.pow_le_pow_right (n:=2) (by decide) far
      have b := Nat.ge_two_pow_of_testBit bit
      omega
    intro h
    have mem : i ∈ slots w n := List.mem_filter.mpr ⟨List.mem_range.mpr low, bit⟩
    rw [← h] at mem
    exact diff ((List.mem_filter.mp mem).2.trans bit.symm)
  change (slots w t).length < (slots w n).length
  have le := sub.length_le
  have ne : (slots w t).length ≠ (slots w n).length := fun h => unequal (sub.length_eq.mp h)
  omega

private theorem count_le {w : Nat} (k n : Nat) (hn : n<2^w) : count k n ≤ size w n := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases h : n=0
    · simp [count,h]
    have shr := remove_lt w n hn h
    have bound : n &&& (n-1) < 2^w := Nat.lt_of_le_of_lt Nat.and_le_left hn
    have prev := ih _ bound
    simpa only [count,if_neg h] using Nat.succ_le_of_lt (Nat.lt_of_le_of_lt prev shr)

def lowerCount (width fuel n : Nat) := count fuel (n % 2^width)

theorem lowerCount_le (w k n : Nat) : lowerCount w k n ≤ size w n := by
  have clip : slots w (n % 2^w) = slots w n := by
    apply List.filter_congr
    intro i hi
    have low : i<w := List.mem_range.mp hi
    simp [Nat.testBit_mod_two_pow, low]
  change count k (n % 2^w) ≤ (slots w n).length
  rw [← clip]
  exact count_le k _ (Nat.mod_lt n (Nat.two_pow_pos w))

/-- Improving a lower estimate of size preserves success of the Hall checker. -/
theorem passes_mono {α : Type} (join : α → α → α) (low high : α → Nat)
    (le : ∀ x, low x ≤ high x) (target : Nat) (rows : List (List α)) (need : Nat) (a : α)
    (ok : passes join low target rows need a = true) : passes join high target rows need a = true := by
  induction rows generalizing need a with
  | nil =>
    simp only [passes,decide_eq_true_eq] at *
    exact ok.elim Or.inl (fun h => Or.inr (Nat.le_trans h (le a)))
  | cons row tail ih =>
    by_cases enough : target ≤ high a
    · simp [passes,enough]
    have lowSmall : ¬target ≤ low a := fun h => enough (Nat.le_trans h (le a))
    by_cases impossible : tail.length+1<need
    · simp [passes,enough,impossible]
    cases need with
    | zero => simp [passes,lowSmall,impossible] at ok
    | succ k =>
      simp only [passes,if_neg lowSmall,if_neg impossible,Bool.and_eq_true] at ok
      simp only [passes,if_neg enough,if_neg impossible,Bool.and_eq_true]
      exact ⟨ih _ _ ok.1, List.all_eq_true.mpr (fun q hq => ih _ _ (List.all_eq_true.mp ok.2 q hq))⟩

#print axioms lowerCount_le
#print axioms passes_mono

end PrimeWidth.FastCount
