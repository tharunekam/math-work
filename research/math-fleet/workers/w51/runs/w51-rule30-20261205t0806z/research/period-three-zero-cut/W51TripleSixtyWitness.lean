import W51TripleEscape

namespace W51.TripleSixtyWitness
open W51.TripleEscape

/-- A finite row attaining age 85 in the sixty-bit padded family. -/
theorem latest_example : Hit 2854209934150513904 85 ∧
    ∀ t,t<85 → ¬Hit 2854209934150513904 t := by
  let n := 713552483537628476
  have before : ∀ i : Fin 27,good (sample n i.val)=true := by decide +kernel
  have exit : good (sample n 27)=false := by decide +kernel
  have late : delay (sample n 27)=4 := by decide +kernel
  have result := first_witness n 27 (fun j hj => before ⟨j,hj⟩) exit
  change Hit (4*n) (3*27+delay (sample n 27)) ∧
    ∀ t,t<3*27+delay (sample n 27) → ¬Hit (4*n) t at result
  rw [late] at result
  exact result

def clock101 (t : Nat) : Bool := decide (t%3≠1)

theorem rotated_example :
    (clock101 84=true ∧ W51.ForcedPacked.cells clock101 751632336745723983 84 0=clock101 85) ∧
    ∀ t : Fin 84,¬(clock101 t.val=true ∧
      W51.ForcedPacked.cells clock101 751632336745723983 t.val 0=clock101 (t.val+1)) := by
  decide +kernel

#print axioms rotated_example
#print axioms latest_example
end W51.TripleSixtyWitness
