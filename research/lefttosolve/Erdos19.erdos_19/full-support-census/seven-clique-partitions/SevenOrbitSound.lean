import SevenOrbitTable
namespace E19Seven

def Classified (cols : List Nat) : Prop :=
  ∃ rows∈sevenModels, ∃ order : List Nat, order.Perm (List.range 7) ∧
    columnsOf (order.map (fun i => rows[i]!))=cols

theorem certifies_sound (cols : List Nat) (ok : certifies cols = true) : Classified cols := by
  let c := orbitTable.lookup (orbitKey cols)
  let m := c%16
  let order := lineOrder c
  change decide (m<sevenModels.length ∧ order.mergeSort (· ≤ ·)=List.range 7 ∧
    columnsOf (order.map (fun i => (sevenModels[m]!)[i]!))=cols)=true at ok
  obtain ⟨bound,sorted,same⟩ := of_decide_eq_true ok
  have mem : sevenModels[m]!∈sevenModels := by
    rw [getElem!_pos sevenModels m bound]
    exact List.getElem_mem bound
  refine ⟨sevenModels[m]!,mem,order,?_,same⟩
  rw [←sorted]
  exact (List.mergeSort_perm order (· ≤ ·)).symm

theorem checked_columns (all : cores.all validatedCore=true) {cols : List Nat}
    (found : cols∈sevenColumns) : Classified cols := by
  obtain ⟨core,hCore,hc⟩ := List.mem_flatMap.mp found
  obtain ⟨counts,hCounts,hcols⟩ := List.mem_flatMap.mp hc
  have good := List.all_eq_true.mp all core hCore
  have goodCounts := List.all_eq_true.mp good counts hCounts
  exact certifies_sound cols (List.all_eq_true.mp goodCounts cols hcols)
end E19Seven
#print axioms E19Seven.checked_columns
