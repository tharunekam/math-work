import PhysicalMaskedDecision

namespace Erdos142Interval90.WholeRight
open FourTermInterval
open Erdos142Interval90.PhysicalDecision (Certificate Known)
open Erdos142Interval90.PhysicalMaskedDecision (check sound)

def Safe (left : Nat) : Prop := ∀ s : Nat → Bool, Free s 90 → Known s left → count s 45 45 ≤ 19

theorem safe_of_check {left : Nat} {tree : Certificate} (ok : check 19 left 0 tree = true) : Safe left := by
  intro s free known
  exact sound free tree 19 left 0 known (by simp) ok

def Bank (words : List Nat) : Prop := ∀ left ∈ words, Safe left

theorem empty_bank : Bank [] := by
  intro left mem
  simp at mem

theorem cons_bank {w : Nat} {words : List Nat} (h : Safe w) (rest : Bank words) :
    Bank (w :: words) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact h
  · exact rest x tail

theorem append_banks {a b : List Nat} (ha : Bank a) (hb : Bank b) : Bank (a++b) := by
  intro w mem
  exact (List.mem_append.mp mem).elim (ha w) (hb w)

theorem safe_of_subset {core left : Nat} (safe : Safe core) (sub : core &&& left = core) : Safe left := by
  intro s free held
  apply safe s free
  intro j hit
  have h := congrArg (fun n : Nat => n.testBit j) sub
  change (core &&& left).testBit j = core.testBit j at h
  rw [Nat.testBit_and,hit] at h
  exact held j (by simpa using h)

def covered (cores : List Nat) (left : Nat) : Bool :=
  cores.any (fun core => decide (core &&& left = core))

theorem safe_of_covered {cores : List Nat} (bank : Bank cores) {left : Nat}
    (ok : covered cores left = true) : Safe left := by
  obtain ⟨core,mem,contained⟩ := List.any_eq_true.mp ok
  exact safe_of_subset (bank core mem) (of_decide_eq_true contained)

#print axioms safe_of_check
#print axioms safe_of_covered
end Erdos142Interval90.WholeRight
