import FiniteLower
import ExtremalH2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace W241Bounds

open W40Coloring OrderedRun W241EndpointWitness

/-- In either explicit extremal coloring, each seven-point choice contains an odd quadruple. -/
private theorem first_sevens :
    (choices points 7).all (fun xs => !(everyQuadrupleEven color xs)) = true := by
  decide +kernel

private theorem second_sevens :
    (choices points 7).all (fun xs => !(everyQuadrupleEven fourColor xs)) = true := by
  decide +kernel

private theorem cardinal_limit {bits count bound : Nat}
    (cert : (choices points 7).all (fun xs => !(everyQuadrupleEven (colorFor bits) xs)) = true)
    (w : BoundedEvenSet (finPaint bits) count bound) : count ≤ 6 := by
  by_cases small : count ≤ 6
  · exact small
  obtain ⟨lo,hi,s,card,range,span,even⟩ := w
  have seven : 7 ≤ s.card := by omega
  obtain ⟨t,sub,size⟩ := Finset.exists_subset_card_eq seven
  have chosen : BoundedEvenSet (finPaint bits) 7 bound := by
    refine ⟨lo,hi,t,size,fun p hp => range p (sub hp),span,?_⟩
    intro a ha b hb c hc d hd ab bc cd
    exact even a (sub ha) b (sub hb) c (sub hc) d (sub hd) ab bc cd
  obtain ⟨xs,ordered,len,evenList,_⟩ := list_of_even_set_card (by decide) chosen
  have enumerated : xs ∈ choices points 7 := len ▸ choices_complete ordered
  have rejects := List.all_eq_true.mp cert xs enumerated
  simp [evenList] at rejects

/-- Both witnesses satisfy all seven H2 signs and the monochromatic exclusions,
yet every parity-even subset of either coloring has at most six vertices. -/
theorem extremal_cardinality_bounds {count bound : Nat} :
    (BoundedEvenSet (Extremal.paint colorBits) count bound → count ≤ 6) ∧
    (BoundedEvenSet (Extremal.paint fourBits) count bound → count ≤ 6) :=
  ⟨cardinal_limit first_sevens, cardinal_limit second_sevens⟩

/-- Seven vertices cannot be guaranteed in the H2 branch, even with an
arbitrarily large endpoint allowance. -/
theorem universal_cardinality_bound {count bound : Nat}
    (uniform : ∀ h : Coloring, Extremal.Instance h → BoundedEvenSet h count bound) : count ≤ 6 :=
  extremal_cardinality_bounds.1 (uniform (Extremal.paint colorBits) Extremal.firstInstance)

#print axioms extremal_cardinality_bounds
#print axioms universal_cardinality_bound

end W241Bounds
