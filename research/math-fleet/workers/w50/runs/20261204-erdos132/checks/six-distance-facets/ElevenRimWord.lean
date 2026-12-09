import CyclicSmallWords

namespace Erdos132.CyclicSmallWords
open Erdos132.CircleChordProgressions renaming sq → chordNormSq

def bare11 := "0123043142420334211332024101144030401224104322123301034"
def bareRim11 (i : Nat) : Fin 11 :=
  ([0,1,4,6,2,10,3,8,9,7,5] : List (Fin 11))[i%11]?.getD 0

set_option maxRecDepth 100000 in
theorem bare_catalogue : Erdos132.SixColourFacets.words11[60]?=some bare11 := by decide

set_option maxRecDepth 100000 in
theorem bare_covers : ∀ a : Fin 11, ∃ j : Fin 11, bareRim11 j.val=a := by decide

set_option maxRecDepth 100000 in
private theorem bare_data : ∀ i : Fin 11,
    (bareRim11 (i.val+1)≠bareRim11 i.val ∧ hue bare11 (bareRim11 (i.val+1)) (bareRim11 i.val)=0) ∧
    (bareRim11 (i.val+2)≠bareRim11 i.val ∧ hue bare11 (bareRim11 (i.val+2)) (bareRim11 i.val)=3) ∧
    (bareRim11 (i.val+3)≠bareRim11 i.val ∧ hue bare11 (bareRim11 (i.val+3)) (bareRim11 i.val)=4) := by decide

/-- The only capped five-distance word at order eleven is a full regular
eleven-gon. All of its adjacent, second, and third chords are read from the word. -/
theorem regular_eleven (site : Fin 11 → ℂ) (inj : Function.Injective site) (value : Nat → ℝ)
    (measured : ∀ a b, a≠b → chordNormSq (site a-site b)=value (hue bare11 a b)) :
    ∃ C W q : ℂ, W≠0 ∧ q^11=1 ∧ q≠1 ∧ ∀ i, i≤11 → site (bareRim11 i)=C+W*q^i := by
  apply Erdos132.OddClosedWalk.from_positions (fun i => site (bareRim11 i)) (t:=5) (by decide)
    (L:=value 0) (H:=value 3) (J:=value 4) (inj.ne (by decide)) (by rfl)
  · intro i hi
    obtain ⟨h,e⟩ := (bare_data ⟨i,by omega⟩).1
    exact (measured _ _ h).trans (congrArg value e)
  · intro i hi
    obtain ⟨h,e⟩ := (bare_data ⟨i,by omega⟩).2.1
    exact (measured _ _ h).trans (congrArg value e)
  · intro i hi
    obtain ⟨h,e⟩ := (bare_data ⟨i,by omega⟩).2.2
    exact (measured _ _ h).trans (congrArg value e)

end Erdos132.CyclicSmallWords
#print axioms Erdos132.CyclicSmallWords.bare_catalogue
#print axioms Erdos132.CyclicSmallWords.bare_covers
#print axioms Erdos132.CyclicSmallWords.regular_eleven
