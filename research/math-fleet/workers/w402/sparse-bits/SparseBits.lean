import Std

namespace W402.SparseBits

/-- The eight-bit field at residue 2^i modulo 211 contains i, for every possible
edge position in a graph on 21 vertices. -/
private def positions : Nat := 0x696a946b1b95226cbf1c39962723466d5ec0311d4d3a7e979f2818244a470a6e645fa6c10d32521e7a4eb93b717f1398ada089296719bd255c4b9d48620b786fab655a60a9a73fc2410eca33c453cf1f437b074f10ba753ccc72b2803514b599c6ae8fa1558a832ad168931a21be3826455d304c7d9e17490963a50c5179b87012ac8866bc5b9c6177aa59a83e40c9c3ce42060f74cbb134b4c58e5482d0922037442f7c1608a450b71187bb9b76583dc8cd0573b0b38d8191362e15a3b6869a57c704af8c902da28556038b2c84022b010000

def position (single : Nat) : Nat :=
  (positions >>> (8*(single%211))) &&& 255

/-- A fast ordinary-kernel logarithm on the powers of two used by the graph
search. The checked equality supplies the general fallback outside that table. -/
def singletonIndex (single : Nat) : Nat :=
  if 2^(position single) = single then position single else single.log2

theorem singletonIndex_eq_log2 (single : Nat) : singletonIndex single = single.log2 := by
  by_cases correct : 2^(position single) = single
  · have exponent := congrArg Nat.log2 correct
    simpa only [singletonIndex,if_pos correct,Nat.log2_two_pow] using exponent
  · simp only [singletonIndex,if_neg correct]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem positions_correct : ∀ i : Fin 210, position (2^i.val) = i.val := by
  decide +kernel

/-- Check the selected positions by clearing the lowest bit. The reconstruction
guard suffices for soundness even when the supplied mask exceeds the table. -/
def allBits (test : Nat → Bool) : Nat → Nat → Bool
  | 0, mask => decide (mask = 0)
  | fuel+1, mask =>
    if mask = 0 then true
    else
      let rest := mask &&& (mask-1)
      let i := position (mask-rest)
      decide (mask = rest ||| 2^i) && test i && allBits test fuel rest

theorem allBits_sound (test : Nat → Bool) (fuel mask index : Nat)
    (checked : allBits test fuel mask = true) (selected : mask.testBit index = true) :
    test index = true := by
  induction fuel generalizing mask with
  | zero =>
    have empty : mask = 0 := by simpa only [allBits,decide_eq_true_eq] using checked
    simp [empty] at selected
  | succ fuel ih =>
    by_cases empty : mask = 0
    · simp [empty] at selected
    let rest := mask &&& (mask-1)
    let i := position (mask-rest)
    have valid : ((mask = rest ||| 2^i) ∧ test i = true) ∧ allBits test fuel rest = true := by
      simpa only [allBits,if_neg empty,Bool.and_eq_true,decide_eq_true_eq,rest,i] using checked
    by_cases hit : index = i
    · simpa only [hit] using valid.1.2
    have next : rest.testBit index = true := by
      rw [valid.1.1,Nat.testBit_or,Nat.testBit_two_pow_of_ne (Ne.symm hit),Bool.or_false] at selected
      exact selected
    exact ih rest valid.2 next

#print axioms singletonIndex_eq_log2
#print axioms positions_correct
#print axioms allBits_sound

end W402.SparseBits
