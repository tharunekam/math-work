import CatalogueCNF

namespace Erdos142Interval90.GeometricSubstitution
open FourTermInterval Erdos142Interval90.CatalogueCNF

inductive Reason where
  | emptySite (point : Nat)
  | progression (start step : Nat)

structure Entry where
  mask : Nat
  reason : Reason

def covered (yes : Nat → Bool) (m j : Nat) : Bool := yes j || m.testBit j

def approved (yes no : Nat → Bool) (n : Nat) (e : Entry) : Bool :=
  match e.reason with
  | .emptySite i => decide (i < n) && no i && e.mask.testBit i
  | .progression a d =>
    decide (0 < d ∧ a+3*d<n) && covered yes e.mask a && covered yes e.mask (a+d) &&
      covered yes e.mask (a+2*d) && covered yes e.mask (a+3*d)

theorem forbids {yes no s : Nat → Bool} {n : Nat} (e : Entry) (free : Free s n)
    (present : ∀ i < n, yes i = true → s i = true)
    (absent : ∀ i < n, no i = true → s i = false)
    (valid : approved yes no n e = true) : ¬ Contains s n e.mask := by
  intro chosen
  have take (i : Nat) (inside : i < n) (h : covered yes e.mask i = true) : s i = true := by
    rcases Bool.or_eq_true_iff.mp h with p | p
    · exact present i inside p
    · exact chosen i inside p
  cases h : e.reason with
  | emptySite i =>
    simp only [approved,h,Bool.and_eq_true,decide_eq_true_eq] at valid
    have off := absent i valid.1.1 valid.1.2
    have on := chosen i valid.1.1 valid.2
    simp [off] at on
  | progression a d =>
    simp only [approved,h,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨pos,inside⟩,a0⟩,a1⟩,a2⟩,a3⟩ := valid
    exact free a d pos inside (take _ (by omega) a0) (take _ (by omega) a1)
      (take _ (by omega) a2) (take _ inside a3)

theorem bound {n k : Nat} {yes no : Nat → Bool} {data : List Entry}
    (ok : data.all (approved yes no n) = true)
    (coverage : ∀ {s : Nat → Bool}, Free s n → k ≤ count s 0 n →
      ∃ m ∈ data.map Entry.mask, Contains s n m)
    {s : Nat → Bool} (free : Free s n) (present : ∀ i < n, yes i = true → s i = true)
    (absent : ∀ i < n, no i = true → s i = false) : count s 0 n < k := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨m,listed,incl⟩ := coverage free enough
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp listed
  exact forbids e free present absent (List.all_eq_true.mp ok e he) incl

#print axioms forbids
#print axioms bound
end Erdos142Interval90.GeometricSubstitution
