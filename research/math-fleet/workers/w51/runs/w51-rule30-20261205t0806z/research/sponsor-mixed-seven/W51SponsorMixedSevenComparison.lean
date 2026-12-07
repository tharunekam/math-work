import W51SponsorMixedSeven
import Ruliology.CellularAutomata.Rule30LongRunTails

/-! The sponsor's published width-five tail language contains a rotation
of the primitive length-21 example. A length-29 mixture gives an explicit
comparison beyond that particular tail language.

The width-five language and its minimized automaton are due to Katip
Kurtuluş and the contributors credited in Rule30LongRunTails, PRs 437
and 456. The exclusion of the mixed family uses W51SponsorMixedSeven. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.SponsorMixedSevenComparison

open W51.SponsorMixedSeven
open Ruliology.CellularAutomata.Rule30LongRunTails

def word21 : List Bool := bits (.dark 7) ++ bits (.light 7)
def word29 : List Bool := bits (.dark 7) ++ bits (.dark 7) ++ bits (.light 7)

def rotated (word : List Bool) (offset : Nat) : List Bool :=
  word.drop offset ++ word.take offset

theorem period21_in_published_five :
    (rotated word21 1).take 9 = List.replicate 9 true ∧
    tailOK 5 (longSet 5 9) ((rotated word21 1).drop 9) = true := by
  constructor
  · decide +kernel
  · exact (tailOK5_iff_minDfa35 _).mpr (by decide +kernel)

theorem period29_primitive :
    word29.length = 29 ∧
    ∀ offset : Fin 29, offset.val ≠ 0 → rotated word29 offset.val ≠ word29 := by
  decide +kernel

theorem period29_outside_published_five :
    ∀ offset : Fin 29,
      (rotated word29 offset.val).take 9 = List.replicate 9 true →
      tailOK 5 (longSet 5 9) ((rotated word29 offset.val).drop 9) = false := by
  have rejected : ∀ offset : Fin 29,
      (rotated word29 offset.val).take 9 = List.replicate 9 true →
      tail5MinDfaAccepts 0 ((rotated word29 offset.val).drop 9) = false := by
    decide +kernel
  intro offset black
  cases checked : tailOK 5 (longSet 5 9) ((rotated word29 offset.val).drop 9) with
  | false => rfl
  | true =>
    have accepted := (tailOK5_iff_minDfa35 _).mp checked
    rw [rejected offset black] at accepted
    contradiction

theorem period29_excluded :
    ¬ Ruliology.CellularAutomata.Rule30StripCertificates.EventuallyWord word29 := by
  have result := singleton_excluded [.dark 7, .dark 7, .light 7] (by decide) (by
    intro tile member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact Or.inl rfl)
  simpa only [word29, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc] using result

#print axioms period21_in_published_five
#print axioms period29_primitive
#print axioms period29_outside_published_five
#print axioms period29_excluded
end W51.SponsorMixedSevenComparison
