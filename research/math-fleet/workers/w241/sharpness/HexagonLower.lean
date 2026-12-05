import EndpointWitness

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace W241EndpointWitness

/-- The four-point even-parity condition in the canonical seventeen-label reduction. -/
def evenPacket (paint : Nat → Nat → Nat → Bool) : List Nat → Bool
  | [a,b,c,d] => !((((paint a b c).xor (paint a b d)).xor (paint a c d)).xor (paint b c d))
  | _ => false

def everyQuadrupleEven (paint : Nat → Nat → Nat → Bool) (s : List Nat) : Bool :=
  (choices s 4).all (evenPacket paint)

def evenSixSets (paint : Nat → Nat → Nat → Bool) : List (List Nat) :=
  (choices points 6).filter (everyQuadrupleEven paint)

def diameter (s : List Nat) : Nat := s.getLastD 0 - s.headD 0

theorem fiveThreeSpans : (evenSixSets color).map diameter = List.replicate 11 12 := by
  decide +kernel

theorem fourFourSpans : (evenSixSets fourColor).map diameter =
    List.replicate 7 12 ++ List.replicate 7 11 := by
  decide +kernel

theorem diameter_in_spectrum {paint : Nat → Nat → Nat → Bool} {s : List Nat}
    (sub : s.Sublist points) (six : s.length = 6) (even : everyQuadrupleEven paint s = true) :
    diameter s ∈ (evenSixSets paint).map diameter := by
  have enumerated : s ∈ choices points 6 := six ▸ choices_complete sub
  exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨enumerated, even⟩, rfl⟩

/-- Every convex six-set spans twelve in the first H2 coloring. -/
theorem fiveThreeLower {s : List Nat} (sub : s.Sublist points) (six : s.length = 6)
    (even : everyQuadrupleEven color s = true) : diameter s = 12 := by
  simpa [fiveThreeSpans] using diameter_in_spectrum sub six even

/-- In the second H2 coloring the only possible hexagon spans are eleven and twelve. -/
theorem fourFourLower {s : List Nat} (sub : s.Sublist points) (six : s.length = 6)
    (even : everyQuadrupleEven fourColor s = true) : diameter s = 12 ∨ diameter s = 11 := by
  simpa [fourFourSpans] using diameter_in_spectrum sub six even

#print axioms fiveThreeSpans
#print axioms fourFourSpans
#print axioms diameter_in_spectrum
#print axioms fiveThreeLower
#print axioms fourFourLower

end W241EndpointWitness
