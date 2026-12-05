import Mathlib
import FormalConjectures.ErdosProblems.«30»

/-! Bounded search for completion of a finite integer Golomb ruler. -/

namespace W65.OptimalEight

/-- The list of old differences is extended once per accepted mark.
The branch interval leaves one integer per mark still required after x. -/
def completes (bound : Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, first, marks, used =>
    (List.range' first (bound + 1 - (first + rem))).any fun x =>
      (marks.all fun a => !(used.contains (x - a))) &&
        completes bound rem (x + 1) (x :: marks) (marks.map (fun a => x - a) ++ used)

set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-- No eight distinct marks can be placed in [1,34] subject to the incremental
unique-positive-difference test. Soundness for arbitrary sets is proved separately. -/
theorem no_completion_34 : completes 34 8 1 [] [] = false := by decide

#print axioms no_completion_34
end W65.OptimalEight

namespace W65.OptimalEight

/-- Every Sidon completion survives the search. The remaining marks are taken in
increasing order. Each recorded difference comes from two previously chosen marks. -/
theorem completes_of_sidon (S : Finset Nat) (hS : IsSidon (S : Set Nat))
    (bound fuel first : Nat) (marks used : List Nat) (avail : Finset Nat)
    (hm : ∀ a ∈ marks, a ∈ S ∧ a < first)
    (hu : ∀ d ∈ used, ∃ a ∈ marks, ∃ b ∈ marks, b < a ∧ d = a - b)
    (ha : ∀ a ∈ avail, a ∈ S ∧ first ≤ a ∧ a ≤ bound)
    (hc : fuel ≤ avail.card) : completes bound fuel first marks used = true := by
  change ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b) at hS
  induction fuel generalizing first marks used avail with
  | zero => rfl
  | succ n ih =>
    have hne : avail.Nonempty := Finset.card_pos.mp (by omega)
    let x := avail.min' hne
    have hx : x ∈ avail := Finset.min'_mem _ _
    obtain ⟨hxs, hfirst, hbound⟩ := ha x hx
    have hsmall (y : Nat) (hy : y ∈ avail.erase x) : x < y := by
      obtain ⟨hne', hy'⟩ := Finset.mem_erase.mp hy
      have := Finset.min'_le avail y hy'
      change x ≤ y at this
      omega
    have hrest : n ≤ (avail.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      omega
    have hsubset : avail.erase x ⊆ Finset.Icc (x+1) bound := by
      intro y hy
      exact Finset.mem_Icc.mpr ⟨hsmall y hy, (ha y (Finset.mem_erase.mp hy).2).2.2⟩
    have hroom := Finset.card_le_card hsubset
    rw [Nat.card_Icc] at hroom
    rw [completes]
    apply List.any_eq_true.mpr
    refine ⟨x, List.mem_range'.mpr ⟨x-first, by omega, by simp only [Nat.one_mul]; omega⟩, ?_⟩
    apply Bool.and_eq_true.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro a ha'
      obtain ⟨has, hale⟩ := hm a ha'
      have hnot : x-a ∉ used := by
        intro hd
        obtain ⟨p, hp, q, hq, hqp, heq⟩ := hu (x-a) hd
        obtain ⟨hps, hple⟩ := hm p hp
        obtain ⟨hqs, _⟩ := hm q hq
        have heq' : x + q = p + a := by omega
        rcases hS x hxs p hps q hqs a has heq' with h | h <;> omega
      cases h : used.contains (x-a) with
      | false => rfl
      | true => exact False.elim (hnot (List.contains_iff_mem.mp h))
    · apply ih (avail := avail.erase x)
      · intro a h
        rcases List.mem_cons.mp h with rfl | h'
        · exact ⟨hxs, by omega⟩
        · obtain ⟨hmem, hlt⟩ := hm a h'
          exact ⟨hmem, by omega⟩
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨a, ham, heq⟩ := List.mem_map.mp hd
          refine ⟨x, by simp, a, List.mem_cons_of_mem _ ham, ?_, heq.symm⟩
          have := (hm a ham).2
          omega
        · obtain ⟨a, ham, b, hbm, hlt, e⟩ := hu d hd
          exact ⟨a, List.mem_cons_of_mem _ ham, b, List.mem_cons_of_mem _ hbm, hlt, e⟩
      · intro a h
        obtain ⟨hs, _, htop⟩ := ha a (Finset.mem_erase.mp h).2
        exact ⟨hs, hsmall a h, htop⟩
      · exact hrest

theorem h34_le_seven : Erdos30.h 34 ≤ 7 := by
  classical
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro S h
  obtain ⟨hi, hs⟩ := Finset.mem_filter.mp h
  have hsub := Finset.mem_powerset.mp hi
  by_contra! hc
  have ht := completes_of_sidon S hs 34 8 1 [] [] S (by simp) (by simp)
    (by intro a ha; exact ⟨ha, Finset.mem_Icc.mp (hsub ha)⟩) (by omega)
  rw [no_completion_34] at ht
  contradiction

def sevenMarks : Finset Nat := {1,2,5,10,16,23,33}
def eightMarks : Finset Nat := {1,2,5,10,16,23,33,35}

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem h34_eq_seven : Erdos30.h 34 = 7 := by
  apply Nat.le_antisymm h34_le_seven
  have hc : sevenMarks.card = 7 := by decide
  rw [← hc]
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (by decide), ?_⟩
  change ∀ a ∈ sevenMarks, ∀ b ∈ sevenMarks, ∀ c ∈ sevenMarks, ∀ d ∈ sevenMarks,
    a+c=b+d → (a=b ∧ c=d) ∨ (a=d ∧ c=b)
  decide

theorem eight_le_h35 : 8 ≤ Erdos30.h 35 := by
  have hc : eightMarks.card = 8 := by decide
  rw [← hc]
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (by decide), ?_⟩
  change ∀ a ∈ eightMarks, ∀ b ∈ eightMarks, ∀ c ∈ eightMarks, ∀ d ∈ eightMarks,
    a+c=b+d → (a=b ∧ c=d) ∨ (a=d ∧ c=b)
  decide

#print axioms completes_of_sidon
#print axioms h34_le_seven
#print axioms h34_eq_seven
#print axioms eight_le_h35
end W65.OptimalEight
