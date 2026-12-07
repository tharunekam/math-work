import NineExtremalExamples

namespace Erdos142Interval90.NineCoordinateClosure
open Erdos142Interval90.SparseMidpoint (Free Known)
open Erdos142Interval90.NineExteriorSites (seed forced_five)
open Erdos142Interval90.NineExtremalExamples (words attains)

/-- Negative literals implied by the nine chosen sites. -/
def forbidden : Nat := 2^3 + 2^6 + 2^82 + 2^83 + 2^87

set_option maxHeartbeats 0
set_option maxRecDepth 131072

/-- Every unforced coordinate takes both values among the 156 explicit 40-site words. -/
theorem patterns : ∀ i : Fin 90,
    (words.all (fun w => w.testBit i.val)) = seed.testBit i.val ∧
    (words.all (fun w => !w.testBit i.val)) = forbidden.testBit i.val := by decide +kernel

private theorem absent {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed)
    {i : Nat} (hi : i < 90) (bit : forbidden.testBit i = true) : s i = false := by
  have sites : ∀ j : Fin 90, forbidden.testBit j.val = true →
      j.val = 3 ∨ j.val = 6 ∨ j.val = 82 ∨ j.val = 83 ∨ j.val = 87 := by decide +kernel
  obtain ⟨a,b,c,d,e⟩ := forced_five free known
  rcases sites ⟨i,hi⟩ bit with eq | eq | eq | eq | eq
  · simpa only [eq] using a
  · simpa only [eq] using b
  · simpa only [eq] using c
  · simpa only [eq] using d
  · simpa only [eq] using e

/-- Exact closure for any intermediate family that contains the listed witnesses. -/
theorem coordinates (P : (Nat → Bool) → Prop)
    (legal : ∀ s, P s → Free s 90 ∧ Known s 90 seed)
    (includes : ∀ w ∈ words, P w.testBit) (i : Nat) (hi : i < 90) :
    ((∀ s, P s → s i = true) ↔ seed.testBit i = true) ∧
    ((∀ s, P s → s i = false) ↔ forbidden.testBit i = true) := by
  obtain ⟨present, missing⟩ := patterns ⟨i,hi⟩
  constructor
  · constructor
    · intro h
      apply present.symm.trans
      apply List.all_eq_true.mpr
      intro w member
      exact h _ (includes w member)
    · intro bit s hp
      exact ((legal s hp).2 i bit).2
  · constructor
    · intro h
      apply missing.symm.trans
      apply List.all_eq_true.mpr
      intro w member
      simp [h _ (includes w member)]
    · intro bit s hp
      exact absent (legal s hp).1 (legal s hp).2 hi bit

/-- The same nine positive and five negative literals characterize all universally
fixed coordinates even after restricting to boards of cardinality exactly forty. -/
theorem cardinality_forty (i : Nat) (hi : i < 90) :
    let P := fun s : Nat → Bool =>
      Free s 90 ∧ Known s 90 seed ∧ ((List.range 90).filter s).length = 40
    ((∀ s, P s → s i = true) ↔ seed.testBit i = true) ∧
    ((∀ s, P s → s i = false) ↔ forbidden.testBit i = true) := by
  refine coordinates (fun s => Free s 90 ∧ Known s 90 seed ∧ ((List.range 90).filter s).length = 40)
    (fun _ h => ⟨h.1,h.2.1⟩) ?_ i hi
  intro w member
  obtain ⟨free,exactSize,boundary⟩ := attains member
  exact ⟨free,boundary,exactSize⟩

end Erdos142Interval90.NineCoordinateClosure
