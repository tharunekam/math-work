import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks.Check6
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
private theorem base_8_30738440985099171 : family 8 30738440985099171 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{0,5,7},{0,6,7},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,3,4},{1,3,5},{1,3,6},{1,3,7},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,6,7},{3,4,7},{3,5,7},{3,6,7},{4,5,7},{4,6,7}} := by decide +kernel

private theorem q6_0 : CornerOK .c6 [0,1,7] := by
  change corner 8 [0,1,7] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [0,1,7] = {0,1,2} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_1 : CornerOK .c6 [0,2,8] := by
  change corner 8 [0,2,8] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [0,2,8] = {0,1,3} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_2 : CornerOK .c6 [0,6,12] := by
  change corner 8 [0,6,12] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [0,6,12] = {0,1,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_3 : CornerOK .c6 [1,3,14] := by
  change corner 8 [1,3,14] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [1,3,14] = {0,2,4} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_4 : CornerOK .c6 [1,4,15] := by
  change corner 8 [1,4,15] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [1,4,15] = {0,2,5} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_5 : CornerOK .c6 [1,5,16] := by
  change corner 8 [1,5,16] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [1,5,16] = {0,2,6} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_6 : CornerOK .c6 [2,3,18] := by
  change corner 8 [2,3,18] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [2,3,18] = {0,3,4} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_7 : CornerOK .c6 [2,4,19] := by
  change corner 8 [2,4,19] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [2,4,19] = {0,3,5} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_8 : CornerOK .c6 [2,5,20] := by
  change corner 8 [2,5,20] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [2,5,20] = {0,3,6} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_9 : CornerOK .c6 [3,4,22] := by
  change corner 8 [3,4,22] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [3,4,22] = {0,4,5} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_10 : CornerOK .c6 [3,5,23] := by
  change corner 8 [3,5,23] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [3,5,23] = {0,4,6} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_11 : CornerOK .c6 [4,5,25] := by
  change corner 8 [4,5,25] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [4,5,25] = {0,5,6} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_12 : CornerOK .c6 [4,6,26] := by
  change corner 8 [4,6,26] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [4,6,26] = {0,5,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_13 : CornerOK .c6 [5,6,27] := by
  change corner 8 [5,6,27] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [5,6,27] = {0,6,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_14 : CornerOK .c6 [7,9,14] := by
  change corner 8 [7,9,14] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [7,9,14] = {1,2,4} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_15 : CornerOK .c6 [7,10,15] := by
  change corner 8 [7,10,15] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [7,10,15] = {1,2,5} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_16 : CornerOK .c6 [7,11,16] := by
  change corner 8 [7,11,16] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [7,11,16] = {1,2,6} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_17 : CornerOK .c6 [7,12,17] := by
  change corner 8 [7,12,17] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [7,12,17] = {1,2,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_18 : CornerOK .c6 [8,9,18] := by
  change corner 8 [8,9,18] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [8,9,18] = {1,3,4} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_19 : CornerOK .c6 [8,10,19] := by
  change corner 8 [8,10,19] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [8,10,19] = {1,3,5} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_20 : CornerOK .c6 [8,11,20] := by
  change corner 8 [8,11,20] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [8,11,20] = {1,3,6} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_21 : CornerOK .c6 [8,12,21] := by
  change corner 8 [8,12,21] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [8,12,21] = {1,3,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_22 : CornerOK .c6 [9,10,22] := by
  change corner 8 [9,10,22] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [9,10,22] = {1,4,5} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_23 : CornerOK .c6 [9,11,23] := by
  change corner 8 [9,11,23] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [9,11,23] = {1,4,6} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_24 : CornerOK .c6 [10,11,25] := by
  change corner 8 [10,11,25] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [10,11,25] = {1,5,6} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_25 : CornerOK .c6 [13,14,18] := by
  change corner 8 [13,14,18] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [13,14,18] = {2,3,4} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_26 : CornerOK .c6 [13,15,19] := by
  change corner 8 [13,15,19] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [13,15,19] = {2,3,5} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_27 : CornerOK .c6 [13,16,20] := by
  change corner 8 [13,16,20] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [13,16,20] = {2,3,6} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_28 : CornerOK .c6 [14,17,24] := by
  change corner 8 [14,17,24] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [14,17,24] = {2,4,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_29 : CornerOK .c6 [15,17,26] := by
  change corner 8 [15,17,26] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [15,17,26] = {2,5,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_30 : CornerOK .c6 [16,17,27] := by
  change corner 8 [16,17,27] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [16,17,27] = {2,6,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_31 : CornerOK .c6 [18,21,24] := by
  change corner 8 [18,21,24] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [18,21,24] = {3,4,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_32 : CornerOK .c6 [19,21,26] := by
  change corner 8 [19,21,26] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [19,21,26] = {3,5,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_33 : CornerOK .c6 [20,21,27] := by
  change corner 8 [20,21,27] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [20,21,27] = {3,6,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_34 : CornerOK .c6 [22,24,26] := by
  change corner 8 [22,24,26] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [22,24,26] = {4,5,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem q6_35 : CornerOK .c6 [23,24,27] := by
  change corner 8 [23,24,27] ∈ family 8 30738440985099171 ∧ _
  have edge : corner 8 [23,24,27] = {4,6,7} := by decide +kernel
  rw [base_8_30738440985099171, edge]
  decide +kernel
private theorem qs6 : ∀ q ∈ (stage .c6).model.clauses, CornerOK .c6 q :=
  (all_cons q6_0 (all_cons q6_1 (all_cons q6_2 (all_cons q6_3 (all_cons q6_4 (all_cons q6_5 (all_cons q6_6 (all_cons q6_7 (all_cons q6_8 (all_cons q6_9 (all_cons q6_10 (all_cons q6_11 (all_cons q6_12 (all_cons q6_13 (all_cons q6_14 (all_cons q6_15 (all_cons q6_16 (all_cons q6_17 (all_cons q6_18 (all_cons q6_19 (all_cons q6_20 (all_cons q6_21 (all_cons q6_22 (all_cons q6_23 (all_cons q6_24 (all_cons q6_25 (all_cons q6_26 (all_cons q6_27 (all_cons q6_28 (all_cons q6_29 (all_cons q6_30 (all_cons q6_31 (all_cons q6_32 (all_cons q6_33 (all_cons q6_34 (all_cons q6_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms6 : ∀ r ∈ (stage .c6).maps, MapOK .c6 r :=
  all_nil
theorem result : Registered (stage .c6) := by
  refine ⟨shape8.1,shape8.2,?_,ms6⟩
  rw [← (LinkGeometry.checked .c6).2.2.1]
  exact qs6

#print axioms result
end FleetHelpers.RegisteredLinks.Check6
