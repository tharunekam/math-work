import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks.Check8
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

private theorem shape8 : (pairRows 8).Nodup ∧ (pairRows 8).toFinset = (Finset.univ : Finset (Fin 8)).powersetCard 2 := by decide +kernel
private theorem base_8_66767238002621347 : family 8 66767238002621347 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,4,7},{0,5,6},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,3,4},{1,3,5},{1,3,6},{1,3,7},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,6,7},{3,4,7},{3,5,7},{3,6,7},{4,5,7},{4,6,7},{5,6,7}} := by decide +kernel

private theorem q8_0 : CornerOK .c8 [0,1,7] := by
  change corner 8 [0,1,7] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [0,1,7] = {0,1,2} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_1 : CornerOK .c8 [0,2,8] := by
  change corner 8 [0,2,8] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [0,2,8] = {0,1,3} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_2 : CornerOK .c8 [0,6,12] := by
  change corner 8 [0,6,12] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [0,6,12] = {0,1,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_3 : CornerOK .c8 [1,3,14] := by
  change corner 8 [1,3,14] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [1,3,14] = {0,2,4} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_4 : CornerOK .c8 [1,4,15] := by
  change corner 8 [1,4,15] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [1,4,15] = {0,2,5} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_5 : CornerOK .c8 [1,5,16] := by
  change corner 8 [1,5,16] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [1,5,16] = {0,2,6} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_6 : CornerOK .c8 [2,3,18] := by
  change corner 8 [2,3,18] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [2,3,18] = {0,3,4} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_7 : CornerOK .c8 [2,4,19] := by
  change corner 8 [2,4,19] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [2,4,19] = {0,3,5} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_8 : CornerOK .c8 [2,5,20] := by
  change corner 8 [2,5,20] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [2,5,20] = {0,3,6} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_9 : CornerOK .c8 [3,4,22] := by
  change corner 8 [3,4,22] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [3,4,22] = {0,4,5} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_10 : CornerOK .c8 [3,5,23] := by
  change corner 8 [3,5,23] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [3,5,23] = {0,4,6} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_11 : CornerOK .c8 [3,6,24] := by
  change corner 8 [3,6,24] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [3,6,24] = {0,4,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_12 : CornerOK .c8 [4,5,25] := by
  change corner 8 [4,5,25] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [4,5,25] = {0,5,6} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_13 : CornerOK .c8 [7,9,14] := by
  change corner 8 [7,9,14] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [7,9,14] = {1,2,4} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_14 : CornerOK .c8 [7,10,15] := by
  change corner 8 [7,10,15] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [7,10,15] = {1,2,5} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_15 : CornerOK .c8 [7,11,16] := by
  change corner 8 [7,11,16] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [7,11,16] = {1,2,6} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_16 : CornerOK .c8 [7,12,17] := by
  change corner 8 [7,12,17] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [7,12,17] = {1,2,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_17 : CornerOK .c8 [8,9,18] := by
  change corner 8 [8,9,18] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [8,9,18] = {1,3,4} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_18 : CornerOK .c8 [8,10,19] := by
  change corner 8 [8,10,19] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [8,10,19] = {1,3,5} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_19 : CornerOK .c8 [8,11,20] := by
  change corner 8 [8,11,20] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [8,11,20] = {1,3,6} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_20 : CornerOK .c8 [8,12,21] := by
  change corner 8 [8,12,21] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [8,12,21] = {1,3,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_21 : CornerOK .c8 [9,10,22] := by
  change corner 8 [9,10,22] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [9,10,22] = {1,4,5} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_22 : CornerOK .c8 [9,11,23] := by
  change corner 8 [9,11,23] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [9,11,23] = {1,4,6} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_23 : CornerOK .c8 [10,11,25] := by
  change corner 8 [10,11,25] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [10,11,25] = {1,5,6} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_24 : CornerOK .c8 [13,14,18] := by
  change corner 8 [13,14,18] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [13,14,18] = {2,3,4} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_25 : CornerOK .c8 [13,15,19] := by
  change corner 8 [13,15,19] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [13,15,19] = {2,3,5} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_26 : CornerOK .c8 [13,16,20] := by
  change corner 8 [13,16,20] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [13,16,20] = {2,3,6} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_27 : CornerOK .c8 [14,17,24] := by
  change corner 8 [14,17,24] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [14,17,24] = {2,4,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_28 : CornerOK .c8 [15,17,26] := by
  change corner 8 [15,17,26] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [15,17,26] = {2,5,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_29 : CornerOK .c8 [16,17,27] := by
  change corner 8 [16,17,27] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [16,17,27] = {2,6,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_30 : CornerOK .c8 [18,21,24] := by
  change corner 8 [18,21,24] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [18,21,24] = {3,4,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_31 : CornerOK .c8 [19,21,26] := by
  change corner 8 [19,21,26] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [19,21,26] = {3,5,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_32 : CornerOK .c8 [20,21,27] := by
  change corner 8 [20,21,27] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [20,21,27] = {3,6,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_33 : CornerOK .c8 [22,24,26] := by
  change corner 8 [22,24,26] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [22,24,26] = {4,5,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_34 : CornerOK .c8 [23,24,27] := by
  change corner 8 [23,24,27] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [23,24,27] = {4,6,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem q8_35 : CornerOK .c8 [25,26,27] := by
  change corner 8 [25,26,27] ∈ family 8 66767238002621347 ∧ _
  have edge : corner 8 [25,26,27] = {5,6,7} := by decide +kernel
  rw [base_8_66767238002621347, edge]
  decide +kernel
private theorem qs8 : ∀ q ∈ (stage .c8).model.clauses, CornerOK .c8 q :=
  (all_cons q8_0 (all_cons q8_1 (all_cons q8_2 (all_cons q8_3 (all_cons q8_4 (all_cons q8_5 (all_cons q8_6 (all_cons q8_7 (all_cons q8_8 (all_cons q8_9 (all_cons q8_10 (all_cons q8_11 (all_cons q8_12 (all_cons q8_13 (all_cons q8_14 (all_cons q8_15 (all_cons q8_16 (all_cons q8_17 (all_cons q8_18 (all_cons q8_19 (all_cons q8_20 (all_cons q8_21 (all_cons q8_22 (all_cons q8_23 (all_cons q8_24 (all_cons q8_25 (all_cons q8_26 (all_cons q8_27 (all_cons q8_28 (all_cons q8_29 (all_cons q8_30 (all_cons q8_31 (all_cons q8_32 (all_cons q8_33 (all_cons q8_34 (all_cons q8_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms8 : ∀ r ∈ (stage .c8).maps, MapOK .c8 r :=
  all_nil
theorem result : Registered (stage .c8) := by
  refine ⟨shape8.1,shape8.2,?_,ms8⟩
  rw [← (LinkGeometry.checked .c8).2.2.1]
  exact qs8

#print axioms result
end FleetHelpers.RegisteredLinks.Check8
