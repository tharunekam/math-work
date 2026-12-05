import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks.Check7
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
private theorem base_8_30738491954281379 : family 8 30738491954281379 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{0,5,7},{0,6,7},{1,2,4},{1,2,5},{1,2,6},{1,3,4},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{1,5,6},{1,5,7},{1,6,7},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,6,7},{3,4,7},{3,5,7},{3,6,7},{4,5,7},{4,6,7}} := by decide +kernel
private theorem base_9_3607389430744597176186659 : family 9 3607389430744597176186659 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,2,8},{0,3,4},{0,3,5},{0,3,6},{0,3,8},{0,4,5},{0,4,6},{0,4,8},{0,5,6},{0,5,7},{0,6,7},{0,7,8},{1,2,4},{1,2,5},{1,2,6},{1,2,8},{1,3,4},{1,3,5},{1,3,6},{1,3,8},{1,4,5},{1,4,6},{1,4,8},{1,5,6},{1,5,7},{1,6,7},{1,7,8},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,5,8},{2,6,7},{2,6,8},{2,7,8},{3,4,7},{3,5,7},{3,5,8},{3,6,7},{3,6,8},{3,7,8},{4,5,7},{4,5,8},{4,6,7},{4,6,8},{4,7,8},{5,6,8}} := by decide +kernel
private theorem link_8_66819022_30738491954281379 : pairFamily 8 66819022 = {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
private theorem q7_0 : CornerOK .c7 [0,1,7] := by
  change corner 8 [0,1,7] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [0,1,7] = {0,1,2} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_1 : CornerOK .c7 [0,2,8] := by
  change corner 8 [0,2,8] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [0,2,8] = {0,1,3} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_2 : CornerOK .c7 [0,6,12] := by
  change corner 8 [0,6,12] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [0,6,12] = {0,1,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_3 : CornerOK .c7 [1,3,14] := by
  change corner 8 [1,3,14] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [1,3,14] = {0,2,4} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_4 : CornerOK .c7 [1,4,15] := by
  change corner 8 [1,4,15] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [1,4,15] = {0,2,5} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_5 : CornerOK .c7 [1,5,16] := by
  change corner 8 [1,5,16] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [1,5,16] = {0,2,6} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_6 : CornerOK .c7 [2,3,18] := by
  change corner 8 [2,3,18] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [2,3,18] = {0,3,4} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_7 : CornerOK .c7 [2,4,19] := by
  change corner 8 [2,4,19] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [2,4,19] = {0,3,5} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_8 : CornerOK .c7 [2,5,20] := by
  change corner 8 [2,5,20] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [2,5,20] = {0,3,6} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_9 : CornerOK .c7 [3,4,22] := by
  change corner 8 [3,4,22] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [3,4,22] = {0,4,5} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_10 : CornerOK .c7 [3,5,23] := by
  change corner 8 [3,5,23] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [3,5,23] = {0,4,6} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_11 : CornerOK .c7 [4,5,25] := by
  change corner 8 [4,5,25] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [4,5,25] = {0,5,6} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_12 : CornerOK .c7 [4,6,26] := by
  change corner 8 [4,6,26] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [4,6,26] = {0,5,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_13 : CornerOK .c7 [5,6,27] := by
  change corner 8 [5,6,27] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [5,6,27] = {0,6,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_14 : CornerOK .c7 [7,9,14] := by
  change corner 8 [7,9,14] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [7,9,14] = {1,2,4} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_15 : CornerOK .c7 [7,10,15] := by
  change corner 8 [7,10,15] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [7,10,15] = {1,2,5} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_16 : CornerOK .c7 [7,11,16] := by
  change corner 8 [7,11,16] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [7,11,16] = {1,2,6} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_17 : CornerOK .c7 [8,9,18] := by
  change corner 8 [8,9,18] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [8,9,18] = {1,3,4} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_18 : CornerOK .c7 [8,10,19] := by
  change corner 8 [8,10,19] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [8,10,19] = {1,3,5} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_19 : CornerOK .c7 [8,11,20] := by
  change corner 8 [8,11,20] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [8,11,20] = {1,3,6} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_20 : CornerOK .c7 [9,10,22] := by
  change corner 8 [9,10,22] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [9,10,22] = {1,4,5} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_21 : CornerOK .c7 [9,11,23] := by
  change corner 8 [9,11,23] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [9,11,23] = {1,4,6} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_22 : CornerOK .c7 [10,11,25] := by
  change corner 8 [10,11,25] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [10,11,25] = {1,5,6} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_23 : CornerOK .c7 [10,12,26] := by
  change corner 8 [10,12,26] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [10,12,26] = {1,5,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_24 : CornerOK .c7 [11,12,27] := by
  change corner 8 [11,12,27] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [11,12,27] = {1,6,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_25 : CornerOK .c7 [13,14,18] := by
  change corner 8 [13,14,18] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [13,14,18] = {2,3,4} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_26 : CornerOK .c7 [13,15,19] := by
  change corner 8 [13,15,19] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [13,15,19] = {2,3,5} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_27 : CornerOK .c7 [13,16,20] := by
  change corner 8 [13,16,20] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [13,16,20] = {2,3,6} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_28 : CornerOK .c7 [14,17,24] := by
  change corner 8 [14,17,24] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [14,17,24] = {2,4,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_29 : CornerOK .c7 [15,17,26] := by
  change corner 8 [15,17,26] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [15,17,26] = {2,5,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_30 : CornerOK .c7 [16,17,27] := by
  change corner 8 [16,17,27] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [16,17,27] = {2,6,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_31 : CornerOK .c7 [18,21,24] := by
  change corner 8 [18,21,24] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [18,21,24] = {3,4,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_32 : CornerOK .c7 [19,21,26] := by
  change corner 8 [19,21,26] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [19,21,26] = {3,5,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_33 : CornerOK .c7 [20,21,27] := by
  change corner 8 [20,21,27] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [20,21,27] = {3,6,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_34 : CornerOK .c7 [22,24,26] := by
  change corner 8 [22,24,26] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [22,24,26] = {4,5,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem q7_35 : CornerOK .c7 [23,24,27] := by
  change corner 8 [23,24,27] ∈ family 8 30738491954281379 ∧ _
  have edge : corner 8 [23,24,27] = {4,6,7} := by decide +kernel
  rw [base_8_30738491954281379, edge]
  decide +kernel
private theorem m7_0 : MapOK .c7 ⟨66819022,3607389430744597176186659,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend (family 8 30738491954281379) (pairFamily 8 66819022)) = family 9 3607389430744597176186659
  rw [base_8_30738491954281379,link_8_66819022_30738491954281379,base_9_3607389430744597176186659]
  decide +kernel
private theorem qs7 : ∀ q ∈ (stage .c7).model.clauses, CornerOK .c7 q :=
  (all_cons q7_0 (all_cons q7_1 (all_cons q7_2 (all_cons q7_3 (all_cons q7_4 (all_cons q7_5 (all_cons q7_6 (all_cons q7_7 (all_cons q7_8 (all_cons q7_9 (all_cons q7_10 (all_cons q7_11 (all_cons q7_12 (all_cons q7_13 (all_cons q7_14 (all_cons q7_15 (all_cons q7_16 (all_cons q7_17 (all_cons q7_18 (all_cons q7_19 (all_cons q7_20 (all_cons q7_21 (all_cons q7_22 (all_cons q7_23 (all_cons q7_24 (all_cons q7_25 (all_cons q7_26 (all_cons q7_27 (all_cons q7_28 (all_cons q7_29 (all_cons q7_30 (all_cons q7_31 (all_cons q7_32 (all_cons q7_33 (all_cons q7_34 (all_cons q7_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms7 : ∀ r ∈ (stage .c7).maps, MapOK .c7 r :=
  (all_cons m7_0 all_nil)
theorem result : Registered (stage .c7) := by
  refine ⟨shape8.1,shape8.2,?_,ms7⟩
  rw [← (LinkGeometry.checked .c7).2.2.1]
  exact qs7

#print axioms result
end FleetHelpers.RegisteredLinks.Check7
