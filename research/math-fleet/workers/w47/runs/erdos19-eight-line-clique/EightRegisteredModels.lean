import EightRegisteredForms
import EightAllWitnesses

namespace Erdos19.EightSearch
open E19Seven

/-- Geometric coverage and the finite Lean witnesses together give an actual
point-column permutation to one of the original eight-row models. -/
theorem registered_eight_models (points : List Nat) (inc : Nat → Nat → Bool)
    (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<8 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (full : ∀ p∈points,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP (inc 6))+
      cost (points.countP (inc 7))≤23) :
    ∃ idx masks order,catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm (points.map (eightMask inc)) := by
  obtain ⟨core,counts,viable,form,mem,actual⟩:=
    registered_eight_forms points inc distinct thirteen meet linear sizes full budget
  obtain ⟨idx,masks,order,catalogued,relabelled,aligned⟩:=
    every_eighth_form_classified core counts viable form mem
  exact ⟨idx,masks,order,catalogued,relabelled,aligned.trans actual⟩

#print axioms registered_eight_models
end Erdos19.EightSearch
