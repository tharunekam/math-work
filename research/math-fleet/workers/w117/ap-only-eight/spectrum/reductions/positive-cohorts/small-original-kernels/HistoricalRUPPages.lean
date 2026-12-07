import HistoricalRUPBase

namespace W117HistoricalRUP
open Green17Bridge Green17Bridge.RUP

theorem mixed_consequences (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (os : List Origin) (hv : os.all Origin.valid = true)
    (previous : List Clause) (prior : ∀ c ∈ previous, c.eval f = true)
    (st : List Step)
    (hp : checkAdditions ((os.map Origin.clause) ++ previous).toArray st = true) :
    ∀ s ∈ st, s.1.eval f = true := by
  apply checkAdditions_sound f _ _ st hp
  intro c hc
  have hm : c ∈ os.map Origin.clause ++ previous := by simpa using hc
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
    exact originModels f hf o (List.all_eq_true.mp hv o ho)
  · exact prior c h

end W117HistoricalRUP
#print axioms W117HistoricalRUP.mixed_consequences
