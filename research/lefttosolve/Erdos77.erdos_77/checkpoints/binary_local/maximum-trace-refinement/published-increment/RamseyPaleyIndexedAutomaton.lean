prelude
import RamseyPaleyAutomaton

namespace Erdos77PaleyAutomaton

open Erdos77PaleyBase Erdos77PaleyCompression

private def digit (x : List Nat) (j : Nat) : Nat := (x[j]?).getD 0

private theorem collide_of_all (x y : List Nat) (len : x.length = y.length)
    (all : ∀ j, j < x.length → hit (digit x j) (digit y j) = true) : collide x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact True.intro
    | cons b ys => simp at len
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons b ys =>
      have len' : xs.length = ys.length := by simpa using len
      refine ⟨all 0 (by simp), ih ys len' ?_⟩
      intro j hj
      exact all (j+1) (by simpa using hj)

private def word (s i : Nat) : List Nat := ((actualCode s)[i]?).getD []

private theorem word_eq {s i : Nat} (hi : i < count s) :
    word s i = (actualCode s)[i]'hi := by
  simp [word, List.getElem?_eq_getElem hi]

/-- A single total finite-index word table realizes the whole executable automaton
code. Its inactive rows and its out-of-range coordinates are immaterial. -/
theorem indexed_realization (s : Nat) :
    ∃ W : Nat → Nat → Nat,
      (∀ i, i<count s → ∀ j, j<s → W i j∈outside) ∧
      ∀ i, i<count s → ∀ k, k<count s → i≠k → ∃ j, j<s ∧ hit (W i j) (W k j)=false := by
  let W := fun i j => digit (word s i) j
  have mem (i) (hi : i < count s) : word s i ∈ actualCode s := by
    rw [word_eq hi]
    exact List.getElem_mem hi
  have hword (i) (hi : i < count s) := (actual_separation s).2.1 _ (mem i hi)
  refine ⟨W,?_,?_⟩
  · intro i hi j hj
    have h : j < (word s i).length := by rw [(hword i hi).1]; exact hj
    apply (hword i hi).2
    simpa only [W,digit,List.getElem?_eq_getElem h,Option.getD_some] using List.getElem_mem h
  · intro i hi k hk ne
    apply Classical.byContradiction
    intro none
    have together : collide (word s i) (word s k) := by
      apply collide_of_all _ _ ((hword i hi).1.trans (hword k hk).1.symm)
      intro j hj
      have jb : j < s := (hword i hi).1 ▸ hj
      cases h : hit (W i j) (W k j) with
      | true => rfl
      | false => exact False.elim (none ⟨j,jb,h⟩)
    have eq := (actual_separation s).2.2 _ (mem i hi) _ (mem k hk) together
    rw [word_eq hi,word_eq hk] at eq
    exact ne ((List.getElem_inj (actual_separation s).1).mp eq)

end Erdos77PaleyAutomaton

#print axioms Erdos77PaleyAutomaton.indexed_realization
