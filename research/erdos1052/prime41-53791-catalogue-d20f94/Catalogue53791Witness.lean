import Support53791CatalogueCoverage
import Catalogue53791SuccessorData

namespace Erdos1052.Catalogue53791
open Erdos1052.Support53791.Catalogue WitnessData

private theorem local_law {ps : List Nat} (subset : ps ⊆ candidates)
    (children : ∀ r ∈ rows, r.p ∈ ps → ∀ q ∈ r.children, q ∈ candidates → q ∈ ps)
    (prime : ∀ p ∈ candidates, NoProperDivisor p) : SuccessorLaw (fun p => p ∈ ps) := by
  intro p hp _
  have hfull := subset hp
  rw [candidates_eq] at hfull
  rcases List.mem_append.mp hfull with hb | hr
  · exact Or.inl hb
  · obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
    obtain ⟨sz,apos,sort,sub,eq⟩ := row_sound (List.all_eq_true.mp rows_valid r hr')
    refine Or.inr ⟨sz,prime r.p (subset hp),r.a,r.b,r.children,apos,sort,?_,eq⟩
    intro q hq
    exact ⟨(sub q hq).1,(sub q hq).2.1,children r hr' hp q hq (sub q hq).2.2⟩

theorem both_successor_witnesses_of_prime
    (prime : ∀ p ∈ candidates, NoProperDivisor p) :
    SuccessorLaw (fun p => p ∈ candidates) ∧ SuccessorLaw (fun p => p ∈ kept) := by
  refine ⟨local_law (fun _ hp => hp) (fun _ _ _ _ _ hq => hq) prime, ?_⟩
  apply local_law (fun _ hp => (List.mem_filter.mp hp).1) _ prime
  intro r hr hp q hq _
  apply retained_follows r.p q _ hp
  rw [required_eq]
  exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨q, hq, rfl⟩⟩

#print axioms both_successor_witnesses_of_prime
end Erdos1052.Catalogue53791
