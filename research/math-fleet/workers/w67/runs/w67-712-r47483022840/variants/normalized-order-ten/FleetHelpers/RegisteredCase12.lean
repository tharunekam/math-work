import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks.Check12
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

private theorem shape9 : (pairRows 9).Nodup ∧ (pairRows 9).toFinset = (Finset.univ : Finset (Fin 9)).powersetCard 2 := by decide +kernel
private theorem base_9_3607389430744597176186659 : family 9 3607389430744597176186659 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,2,8},{0,3,4},{0,3,5},{0,3,6},{0,3,8},{0,4,5},{0,4,6},{0,4,8},{0,5,6},{0,5,7},{0,6,7},{0,7,8},{1,2,4},{1,2,5},{1,2,6},{1,2,8},{1,3,4},{1,3,5},{1,3,6},{1,3,8},{1,4,5},{1,4,6},{1,4,8},{1,5,6},{1,5,7},{1,6,7},{1,7,8},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,5,8},{2,6,7},{2,6,8},{2,7,8},{3,4,7},{3,5,7},{3,5,8},{3,6,7},{3,6,8},{3,7,8},{4,5,7},{4,5,8},{4,6,7},{4,6,8},{4,7,8},{5,6,8}} := by decide +kernel

private theorem q12_0 : CornerOK .c12 [0,1,8] := by
  change corner 9 [0,1,8] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [0,1,8] = {0,1,2} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_1 : CornerOK .c12 [0,2,9] := by
  change corner 9 [0,2,9] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [0,2,9] = {0,1,3} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_2 : CornerOK .c12 [0,6,13] := by
  change corner 9 [0,6,13] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [0,6,13] = {0,1,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_3 : CornerOK .c12 [1,3,16] := by
  change corner 9 [1,3,16] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [1,3,16] = {0,2,4} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_4 : CornerOK .c12 [1,4,17] := by
  change corner 9 [1,4,17] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [1,4,17] = {0,2,5} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_5 : CornerOK .c12 [1,5,18] := by
  change corner 9 [1,5,18] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [1,5,18] = {0,2,6} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_6 : CornerOK .c12 [1,7,20] := by
  change corner 9 [1,7,20] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [1,7,20] = {0,2,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_7 : CornerOK .c12 [2,3,21] := by
  change corner 9 [2,3,21] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [2,3,21] = {0,3,4} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_8 : CornerOK .c12 [2,4,22] := by
  change corner 9 [2,4,22] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [2,4,22] = {0,3,5} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_9 : CornerOK .c12 [2,5,23] := by
  change corner 9 [2,5,23] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [2,5,23] = {0,3,6} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_10 : CornerOK .c12 [2,7,25] := by
  change corner 9 [2,7,25] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [2,7,25] = {0,3,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_11 : CornerOK .c12 [3,4,26] := by
  change corner 9 [3,4,26] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [3,4,26] = {0,4,5} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_12 : CornerOK .c12 [3,5,27] := by
  change corner 9 [3,5,27] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [3,5,27] = {0,4,6} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_13 : CornerOK .c12 [3,7,29] := by
  change corner 9 [3,7,29] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [3,7,29] = {0,4,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_14 : CornerOK .c12 [4,5,30] := by
  change corner 9 [4,5,30] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [4,5,30] = {0,5,6} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_15 : CornerOK .c12 [4,6,31] := by
  change corner 9 [4,6,31] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [4,6,31] = {0,5,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_16 : CornerOK .c12 [5,6,33] := by
  change corner 9 [5,6,33] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [5,6,33] = {0,6,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_17 : CornerOK .c12 [6,7,35] := by
  change corner 9 [6,7,35] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [6,7,35] = {0,7,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_18 : CornerOK .c12 [8,10,16] := by
  change corner 9 [8,10,16] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [8,10,16] = {1,2,4} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_19 : CornerOK .c12 [8,11,17] := by
  change corner 9 [8,11,17] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [8,11,17] = {1,2,5} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_20 : CornerOK .c12 [8,12,18] := by
  change corner 9 [8,12,18] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [8,12,18] = {1,2,6} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_21 : CornerOK .c12 [8,14,20] := by
  change corner 9 [8,14,20] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [8,14,20] = {1,2,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_22 : CornerOK .c12 [9,10,21] := by
  change corner 9 [9,10,21] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [9,10,21] = {1,3,4} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_23 : CornerOK .c12 [9,11,22] := by
  change corner 9 [9,11,22] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [9,11,22] = {1,3,5} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_24 : CornerOK .c12 [9,12,23] := by
  change corner 9 [9,12,23] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [9,12,23] = {1,3,6} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_25 : CornerOK .c12 [9,14,25] := by
  change corner 9 [9,14,25] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [9,14,25] = {1,3,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_26 : CornerOK .c12 [10,11,26] := by
  change corner 9 [10,11,26] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [10,11,26] = {1,4,5} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_27 : CornerOK .c12 [10,12,27] := by
  change corner 9 [10,12,27] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [10,12,27] = {1,4,6} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_28 : CornerOK .c12 [10,14,29] := by
  change corner 9 [10,14,29] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [10,14,29] = {1,4,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_29 : CornerOK .c12 [11,12,30] := by
  change corner 9 [11,12,30] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [11,12,30] = {1,5,6} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_30 : CornerOK .c12 [11,13,31] := by
  change corner 9 [11,13,31] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [11,13,31] = {1,5,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_31 : CornerOK .c12 [12,13,33] := by
  change corner 9 [12,13,33] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [12,13,33] = {1,6,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_32 : CornerOK .c12 [13,14,35] := by
  change corner 9 [13,14,35] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [13,14,35] = {1,7,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_33 : CornerOK .c12 [15,16,21] := by
  change corner 9 [15,16,21] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [15,16,21] = {2,3,4} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_34 : CornerOK .c12 [15,17,22] := by
  change corner 9 [15,17,22] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [15,17,22] = {2,3,5} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_35 : CornerOK .c12 [15,18,23] := by
  change corner 9 [15,18,23] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [15,18,23] = {2,3,6} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_36 : CornerOK .c12 [16,19,28] := by
  change corner 9 [16,19,28] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [16,19,28] = {2,4,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_37 : CornerOK .c12 [17,19,31] := by
  change corner 9 [17,19,31] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [17,19,31] = {2,5,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_38 : CornerOK .c12 [17,20,32] := by
  change corner 9 [17,20,32] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [17,20,32] = {2,5,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_39 : CornerOK .c12 [18,19,33] := by
  change corner 9 [18,19,33] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [18,19,33] = {2,6,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_40 : CornerOK .c12 [18,20,34] := by
  change corner 9 [18,20,34] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [18,20,34] = {2,6,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_41 : CornerOK .c12 [19,20,35] := by
  change corner 9 [19,20,35] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [19,20,35] = {2,7,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_42 : CornerOK .c12 [21,24,28] := by
  change corner 9 [21,24,28] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [21,24,28] = {3,4,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_43 : CornerOK .c12 [22,24,31] := by
  change corner 9 [22,24,31] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [22,24,31] = {3,5,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_44 : CornerOK .c12 [22,25,32] := by
  change corner 9 [22,25,32] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [22,25,32] = {3,5,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_45 : CornerOK .c12 [23,24,33] := by
  change corner 9 [23,24,33] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [23,24,33] = {3,6,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_46 : CornerOK .c12 [23,25,34] := by
  change corner 9 [23,25,34] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [23,25,34] = {3,6,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_47 : CornerOK .c12 [24,25,35] := by
  change corner 9 [24,25,35] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [24,25,35] = {3,7,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_48 : CornerOK .c12 [26,28,31] := by
  change corner 9 [26,28,31] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [26,28,31] = {4,5,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_49 : CornerOK .c12 [26,29,32] := by
  change corner 9 [26,29,32] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [26,29,32] = {4,5,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_50 : CornerOK .c12 [27,28,33] := by
  change corner 9 [27,28,33] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [27,28,33] = {4,6,7} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_51 : CornerOK .c12 [27,29,34] := by
  change corner 9 [27,29,34] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [27,29,34] = {4,6,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_52 : CornerOK .c12 [28,29,35] := by
  change corner 9 [28,29,35] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [28,29,35] = {4,7,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem q12_53 : CornerOK .c12 [30,32,34] := by
  change corner 9 [30,32,34] ∈ family 9 3607389430744597176186659 ∧ _
  have edge : corner 9 [30,32,34] = {5,6,8} := by decide +kernel
  rw [base_9_3607389430744597176186659, edge]
  decide +kernel
private theorem qs12 : ∀ q ∈ (stage .c12).model.clauses, CornerOK .c12 q :=
  (all_cons q12_0 (all_cons q12_1 (all_cons q12_2 (all_cons q12_3 (all_cons q12_4 (all_cons q12_5 (all_cons q12_6 (all_cons q12_7 (all_cons q12_8 (all_cons q12_9 (all_cons q12_10 (all_cons q12_11 (all_cons q12_12 (all_cons q12_13 (all_cons q12_14 (all_cons q12_15 (all_cons q12_16 (all_cons q12_17 (all_cons q12_18 (all_cons q12_19 (all_cons q12_20 (all_cons q12_21 (all_cons q12_22 (all_cons q12_23 (all_cons q12_24 (all_cons q12_25 (all_cons q12_26 (all_cons q12_27 (all_cons q12_28 (all_cons q12_29 (all_cons q12_30 (all_cons q12_31 (all_cons q12_32 (all_cons q12_33 (all_cons q12_34 (all_cons q12_35 (all_cons q12_36 (all_cons q12_37 (all_cons q12_38 (all_cons q12_39 (all_cons q12_40 (all_cons q12_41 (all_cons q12_42 (all_cons q12_43 (all_cons q12_44 (all_cons q12_45 (all_cons q12_46 (all_cons q12_47 (all_cons q12_48 (all_cons q12_49 (all_cons q12_50 (all_cons q12_51 (all_cons q12_52 (all_cons q12_53 all_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem ms12 : ∀ r ∈ (stage .c12).maps, MapOK .c12 r :=
  all_nil
theorem result : Registered (stage .c12) := by
  refine ⟨shape9.1,shape9.2,?_,ms12⟩
  rw [← (LinkGeometry.checked .c12).2.2.1]
  exact qs12

#print axioms result
end FleetHelpers.RegisteredLinks.Check12
