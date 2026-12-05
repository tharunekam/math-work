import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks.Check4
open FleetHelpers.LinkCases FleetHelpers.LinkGeometry FleetHelpers.MaskFamilies
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def CornerOK (id : CaseID) (q : List Nat) :=
  corner (stage id).vertices q ∈ family (stage id).vertices (stage id).base ∧
  ∀ e ∈ (corner (stage id).vertices q).powersetCard 2,
    ∃ i ∈ q, i < (pairRows (stage id).vertices).length ∧ pairAt (stage id).vertices i = e

private def MapOK (id : CaseID) (r : Relabel) :=
  Function.Bijective (permFn (stage id).vertices r.permutation) ∧
    relabel (permFn (stage id).vertices r.permutation)
      (extend (family (stage id).vertices (stage id).base) (pairFamily (stage id).vertices r.link)) =
        family ((stage id).vertices+1) r.target

private instance (id : CaseID) (q : List Nat) : Decidable (CornerOK id q) := by
  unfold CornerOK
  infer_instance

private instance (id : CaseID) (r : Relabel) : Decidable (MapOK id r) := by
  unfold MapOK
  infer_instance

private theorem all_nil {α : Type*} {p : α → Prop} : ∀ a ∈ ([] : List α), p a := by simp
private theorem all_cons {α : Type*} {p : α → Prop} {a : α} {l : List α}
    (head : p a) (tail : ∀ b ∈ l, p b) : ∀ b ∈ a::l, p b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact head
  · exact tail b hb

private theorem shape7 : (pairRows 7).Nodup ∧ (pairRows 7).toFinset = (Finset.univ : Finset (Fin 7)).powersetCard 2 := by decide +kernel
private theorem base_7_22798098131 : family 7 22798098131 = {{0,1,2},{0,1,3},{0,1,6},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,5,6},{1,2,4},{1,2,5},{1,2,6},{1,3,4},{1,3,5},{1,4,5},{1,4,6},{2,3,4},{2,3,5},{2,3,6},{2,5,6},{3,4,6},{4,5,6}} := by decide +kernel

private theorem q4_0 : CornerOK .c4 [0,1,6] := by
  change corner 7 [0,1,6] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [0,1,6] = {0,1,2} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_1 : CornerOK .c4 [0,2,7] := by
  change corner 7 [0,2,7] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [0,2,7] = {0,1,3} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_2 : CornerOK .c4 [0,5,10] := by
  change corner 7 [0,5,10] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [0,5,10] = {0,1,6} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_3 : CornerOK .c4 [1,3,12] := by
  change corner 7 [1,3,12] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [1,3,12] = {0,2,4} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_4 : CornerOK .c4 [1,4,13] := by
  change corner 7 [1,4,13] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [1,4,13] = {0,2,5} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_5 : CornerOK .c4 [2,3,15] := by
  change corner 7 [2,3,15] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [2,3,15] = {0,3,4} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_6 : CornerOK .c4 [2,4,16] := by
  change corner 7 [2,4,16] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [2,4,16] = {0,3,5} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_7 : CornerOK .c4 [2,5,17] := by
  change corner 7 [2,5,17] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [2,5,17] = {0,3,6} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_8 : CornerOK .c4 [3,4,18] := by
  change corner 7 [3,4,18] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [3,4,18] = {0,4,5} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_9 : CornerOK .c4 [4,5,20] := by
  change corner 7 [4,5,20] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [4,5,20] = {0,5,6} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_10 : CornerOK .c4 [6,8,12] := by
  change corner 7 [6,8,12] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [6,8,12] = {1,2,4} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_11 : CornerOK .c4 [6,9,13] := by
  change corner 7 [6,9,13] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [6,9,13] = {1,2,5} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_12 : CornerOK .c4 [6,10,14] := by
  change corner 7 [6,10,14] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [6,10,14] = {1,2,6} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_13 : CornerOK .c4 [7,8,15] := by
  change corner 7 [7,8,15] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [7,8,15] = {1,3,4} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_14 : CornerOK .c4 [7,9,16] := by
  change corner 7 [7,9,16] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [7,9,16] = {1,3,5} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_15 : CornerOK .c4 [8,9,18] := by
  change corner 7 [8,9,18] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [8,9,18] = {1,4,5} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_16 : CornerOK .c4 [8,10,19] := by
  change corner 7 [8,10,19] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [8,10,19] = {1,4,6} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_17 : CornerOK .c4 [11,12,15] := by
  change corner 7 [11,12,15] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [11,12,15] = {2,3,4} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_18 : CornerOK .c4 [11,13,16] := by
  change corner 7 [11,13,16] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [11,13,16] = {2,3,5} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_19 : CornerOK .c4 [11,14,17] := by
  change corner 7 [11,14,17] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [11,14,17] = {2,3,6} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_20 : CornerOK .c4 [13,14,20] := by
  change corner 7 [13,14,20] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [13,14,20] = {2,5,6} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_21 : CornerOK .c4 [15,17,19] := by
  change corner 7 [15,17,19] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [15,17,19] = {3,4,6} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem q4_22 : CornerOK .c4 [18,19,20] := by
  change corner 7 [18,19,20] ∈ family 7 22798098131 ∧ _
  have edge : corner 7 [18,19,20] = {4,5,6} := by decide +kernel
  rw [base_7_22798098131, edge]
  decide +kernel
private theorem qs4 : ∀ q ∈ (stage .c4).model.clauses, CornerOK .c4 q :=
  (all_cons q4_0 (all_cons q4_1 (all_cons q4_2 (all_cons q4_3 (all_cons q4_4 (all_cons q4_5 (all_cons q4_6 (all_cons q4_7 (all_cons q4_8 (all_cons q4_9 (all_cons q4_10 (all_cons q4_11 (all_cons q4_12 (all_cons q4_13 (all_cons q4_14 (all_cons q4_15 (all_cons q4_16 (all_cons q4_17 (all_cons q4_18 (all_cons q4_19 (all_cons q4_20 (all_cons q4_21 (all_cons q4_22 all_nil)))))))))))))))))))))))
private theorem ms4 : ∀ r ∈ (stage .c4).maps, MapOK .c4 r :=
  all_nil
theorem result : Registered (stage .c4) := by
  refine ⟨shape7.1,shape7.2,?_,ms4⟩
  rw [← (LinkGeometry.checked .c4).2.2.1]
  exact qs4

#print axioms result
end FleetHelpers.RegisteredLinks.Check4
