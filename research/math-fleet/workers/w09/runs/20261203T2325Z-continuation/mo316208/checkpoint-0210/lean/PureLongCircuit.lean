import CapPoles

namespace MO316208Caps

def pureLongCircuit : List Edge :=
  [.forward 4 4, .backward 5 5, .backward 10 10, .forward 20 20,
   .backward 2 6, .forward 7 3, .forward 10 6, .backward 4 12,
   .forward 15 5, .backward 15 25, .backward 12 28, .forward 30 10]

set_option maxRecDepth 8192 in
theorem pureLongCircuit_checked : checkTerms (pureLongCircuit.flatMap edgeTerms) = true := by
  decide +kernel

theorem pureLongCircuit_zero (n : ℚ) (hn : 40 < n) :
    (pureLongCircuit.map (edgeCost n)).sum = 0 := by
  apply cap_zero_of_check n pureLongCircuit _ pureLongCircuit_checked
  intro e he
  simp only [pureLongCircuit, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst e <;> norm_num [edgeValid] <;> linarith

#print axioms pureLongCircuit_zero

end MO316208Caps
