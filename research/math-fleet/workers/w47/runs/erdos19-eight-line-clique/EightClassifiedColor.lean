import EightRegisteredModels
import EightExactColors

namespace Erdos19.EightSearch
open EightColor E19Seven

private def coloredModels := (models10.map Prod.fst) ++ (models11.map Prod.fst)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem every_catalogue_model_colored :
    catalogue.toList.all coloredModels.contains=true := by decide +kernel

theorem catalogue_packed_entry {idx : Nat} {masks : List Nat}
    (present : catalogue[idx]?=some masks) :
    ∃ k code, k≤13 ∧ E19Packed.good k (masks,code)=true := by
  have member : masks∈catalogue.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? present)
  have found := List.contains_iff_mem.mp
    (List.all_eq_true.mp every_catalogue_model_colored masks member)
  obtain ten|eleven := List.mem_append.mp found
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ten
    exact ⟨10,t.2.1,by decide,(data_for_each (List.all_eq_true.mp all10 t ht)).1⟩
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp eleven
    exact ⟨11,t.2.1,by decide,(data_for_each (List.all_eq_true.mp all11 t ht)).1⟩

private theorem eight_rows_in_every_model :
    catalogue.toList.all (fun masks => masks.length==8)=true := by decide +kernel

theorem catalogue_model_length {idx : Nat} {masks : List Nat}
    (present : catalogue[idx]?=some masks) : masks.length=8 := by
  have member:=Array.mem_toList_iff.mpr (Array.mem_of_getElem? present)
  exact beq_iff_eq.mp (List.all_eq_true.mp eight_rows_in_every_model masks member)

/-- From the executable census index one obtains an actual optimal coloring
function on the representative, including every two-point completion line. -/
theorem optimal_representative {idx : Nat} {masks : List Nat}
    (present : catalogue[idx]? = some masks) :
    ∃ k : Nat,(k=10 ∨ k=11) ∧ (∃ paint : Lines masks → Fin k, Proper masks k paint) ∧
      ∀ j,(∃ paint : Lines masks → Fin j, Proper masks j paint) → k≤j := by
  have member : masks∈catalogue.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? present)
  have found := List.contains_iff_mem.mp
    (List.all_eq_true.mp every_catalogue_model_colored masks member)
  obtain ten|eleven := List.mem_append.mp found
  · obtain ⟨t,ht,htm⟩:=List.mem_map.mp ten
    subst masks
    exact ⟨10,Or.inl rfl,(rank_eight_exact_indices.1 t ht).1,(rank_eight_exact_indices.1 t ht).2⟩
  · obtain ⟨t,ht,htm⟩:=List.mem_map.mp eleven
    subst masks
    exact ⟨11,Or.inr rfl,(rank_eight_exact_indices.2 t ht).1,(rank_eight_exact_indices.2 t ht).2⟩

theorem registered_eight_optimal_representative (points : List Nat) (inc : Nat → Nat → Bool)
    (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<8 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (full : ∀ p∈points,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP (inc 6))+
      cost (points.countP (inc 7))≤23) :
    ∃ idx masks order k,catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm (points.map (eightMask inc)) ∧
      (k=10 ∨ k=11) ∧ (∃ paint : Lines masks → Fin k, Proper masks k paint) ∧
      ∀ j,(∃ paint : Lines masks → Fin j, Proper masks j paint) → k≤j := by
  obtain ⟨idx,masks,order,found,ranked,incidence⟩:=
    registered_eight_models points inc distinct thirteen meet linear sizes full budget
  obtain ⟨k,size,upper,lower⟩:=optimal_representative found
  exact ⟨idx,masks,order,k,found,ranked,incidence,size,upper,lower⟩

#print axioms optimal_representative
#print axioms registered_eight_optimal_representative
end Erdos19.EightSearch
