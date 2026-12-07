import CatalogueCounts
import CentralFibre

namespace Erdos142Interval90.SharpFibre
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre

/-- With an empty list of alternatives, the threshold cannot be attained. -/
theorem below_of_empty {core k : Nat} (excluded : Alternatives core k [])
    {s : Nat → Bool} (free : Free s 90) (right : RightContains s core) :
    count s 0 45 < k := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨word, impossible, _⟩ := excluded free right enough
  exact List.not_mem_nil impossible

/-- Equal populations turn containment of a listed completion into equality of masks. -/
theorem mask_of_alternatives {core k : Nat} {words : List Nat}
    (alternatives : Alternatives core k words)
    (headers : words.all (fun word => decide
      (count word.testBit 0 45 = k ∧ mask word.testBit 0 45 = word)) = true)
    {s : Nat → Bool} (free : Free s 90) (right : RightContains s core)
    (size : count s 0 45 = k) : mask s 0 45 ∈ words := by
  obtain ⟨word, member, contained⟩ := alternatives free right (Nat.le_of_eq size.symm)
  have header := of_decide_eq_true (List.all_eq_true.mp headers word member)
  have same := equal_mask_of_contains contained (header.1.trans size.symm)
  rw [same, header.2]
  exact member

theorem right_of_mask {s : Nat → Bool} {word : Nat} (fixed : mask s 45 45 = word) :
    RightContains s word := by
  intro j inside bit
  have same := mask_testBit s 45 45 j inside
  rw [fixed] at same
  exact same.symm.trans bit

private theorem count_agrees (s t : Nat → Bool) (i j n : Nat)
    (same : ∀ k < n, s (i+k) = t (j+k)) : count s i n = count t j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have head : s i = t j := by simpa using same 0 (Nat.zero_lt_succ n)
    have tail : count s (i+1) n = count t (j+1) n := by
      apply ih
      intro k hk
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using same (k+1) (by omega)
    simp only [count, head, tail]

theorem count_of_mask {s : Nat → Bool} {start width word : Nat}
    (fixed : mask s start width = word) : count s start width = count word.testBit 0 width := by
  apply count_agrees
  intro j inside
  have same := mask_testBit s start width j inside
  rw [fixed] at same
  simpa only [Nat.zero_add] using same.symm

#print axioms right_of_mask
#print axioms count_of_mask
#print axioms below_of_empty
#print axioms mask_of_alternatives
end Erdos142Interval90.SharpFibre
