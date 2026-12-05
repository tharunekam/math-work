import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks.Check9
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
private theorem base_8_27350347158519187 : family 8 27350347158519187 = {{0,1,2},{0,1,3},{0,1,6},{0,2,4},{0,2,5},{0,2,7},{0,3,4},{0,3,5},{0,3,6},{0,3,7},{0,4,5},{0,4,6},{0,5,6},{0,5,7},{0,6,7},{1,2,4},{1,2,5},{1,2,7},{1,3,4},{1,3,5},{1,3,7},{1,4,5},{1,4,6},{1,5,6},{1,5,7},{1,6,7},{2,3,4},{2,3,5},{2,3,6},{2,3,7},{2,4,6},{2,5,6},{2,6,7},{3,4,7},{4,5,7},{4,6,7}} := by decide +kernel
private theorem base_9_3607389430744597176186659 : family 9 3607389430744597176186659 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,2,8},{0,3,4},{0,3,5},{0,3,6},{0,3,8},{0,4,5},{0,4,6},{0,4,8},{0,5,6},{0,5,7},{0,6,7},{0,7,8},{1,2,4},{1,2,5},{1,2,6},{1,2,8},{1,3,4},{1,3,5},{1,3,6},{1,3,8},{1,4,5},{1,4,6},{1,4,8},{1,5,6},{1,5,7},{1,6,7},{1,7,8},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,5,8},{2,6,7},{2,6,8},{2,7,8},{3,4,7},{3,5,7},{3,5,8},{3,6,7},{3,6,8},{3,7,8},{4,5,7},{4,5,8},{4,6,7},{4,6,8},{4,7,8},{5,6,8}} := by decide +kernel
private theorem link_8_251578825_27350347158519187 : pairFamily 8 251578825 = {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
private theorem q9_0 : CornerOK .c9 [0,1,7] := by
  change corner 8 [0,1,7] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [0,1,7] = {0,1,2} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_1 : CornerOK .c9 [0,2,8] := by
  change corner 8 [0,2,8] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [0,2,8] = {0,1,3} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_2 : CornerOK .c9 [0,5,11] := by
  change corner 8 [0,5,11] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [0,5,11] = {0,1,6} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_3 : CornerOK .c9 [1,3,14] := by
  change corner 8 [1,3,14] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [1,3,14] = {0,2,4} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_4 : CornerOK .c9 [1,4,15] := by
  change corner 8 [1,4,15] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [1,4,15] = {0,2,5} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_5 : CornerOK .c9 [1,6,17] := by
  change corner 8 [1,6,17] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [1,6,17] = {0,2,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_6 : CornerOK .c9 [2,3,18] := by
  change corner 8 [2,3,18] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [2,3,18] = {0,3,4} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_7 : CornerOK .c9 [2,4,19] := by
  change corner 8 [2,4,19] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [2,4,19] = {0,3,5} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_8 : CornerOK .c9 [2,5,20] := by
  change corner 8 [2,5,20] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [2,5,20] = {0,3,6} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_9 : CornerOK .c9 [2,6,21] := by
  change corner 8 [2,6,21] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [2,6,21] = {0,3,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_10 : CornerOK .c9 [3,4,22] := by
  change corner 8 [3,4,22] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [3,4,22] = {0,4,5} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_11 : CornerOK .c9 [3,5,23] := by
  change corner 8 [3,5,23] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [3,5,23] = {0,4,6} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_12 : CornerOK .c9 [4,5,25] := by
  change corner 8 [4,5,25] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [4,5,25] = {0,5,6} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_13 : CornerOK .c9 [4,6,26] := by
  change corner 8 [4,6,26] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [4,6,26] = {0,5,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_14 : CornerOK .c9 [5,6,27] := by
  change corner 8 [5,6,27] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [5,6,27] = {0,6,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_15 : CornerOK .c9 [7,9,14] := by
  change corner 8 [7,9,14] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [7,9,14] = {1,2,4} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_16 : CornerOK .c9 [7,10,15] := by
  change corner 8 [7,10,15] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [7,10,15] = {1,2,5} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_17 : CornerOK .c9 [7,12,17] := by
  change corner 8 [7,12,17] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [7,12,17] = {1,2,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_18 : CornerOK .c9 [8,9,18] := by
  change corner 8 [8,9,18] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [8,9,18] = {1,3,4} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_19 : CornerOK .c9 [8,10,19] := by
  change corner 8 [8,10,19] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [8,10,19] = {1,3,5} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_20 : CornerOK .c9 [8,12,21] := by
  change corner 8 [8,12,21] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [8,12,21] = {1,3,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_21 : CornerOK .c9 [9,10,22] := by
  change corner 8 [9,10,22] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [9,10,22] = {1,4,5} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_22 : CornerOK .c9 [9,11,23] := by
  change corner 8 [9,11,23] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [9,11,23] = {1,4,6} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_23 : CornerOK .c9 [10,11,25] := by
  change corner 8 [10,11,25] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [10,11,25] = {1,5,6} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_24 : CornerOK .c9 [10,12,26] := by
  change corner 8 [10,12,26] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [10,12,26] = {1,5,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_25 : CornerOK .c9 [11,12,27] := by
  change corner 8 [11,12,27] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [11,12,27] = {1,6,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_26 : CornerOK .c9 [13,14,18] := by
  change corner 8 [13,14,18] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [13,14,18] = {2,3,4} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_27 : CornerOK .c9 [13,15,19] := by
  change corner 8 [13,15,19] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [13,15,19] = {2,3,5} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_28 : CornerOK .c9 [13,16,20] := by
  change corner 8 [13,16,20] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [13,16,20] = {2,3,6} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_29 : CornerOK .c9 [13,17,21] := by
  change corner 8 [13,17,21] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [13,17,21] = {2,3,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_30 : CornerOK .c9 [14,16,23] := by
  change corner 8 [14,16,23] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [14,16,23] = {2,4,6} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_31 : CornerOK .c9 [15,16,25] := by
  change corner 8 [15,16,25] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [15,16,25] = {2,5,6} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_32 : CornerOK .c9 [16,17,27] := by
  change corner 8 [16,17,27] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [16,17,27] = {2,6,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_33 : CornerOK .c9 [18,21,24] := by
  change corner 8 [18,21,24] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [18,21,24] = {3,4,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_34 : CornerOK .c9 [22,24,26] := by
  change corner 8 [22,24,26] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [22,24,26] = {4,5,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem q9_35 : CornerOK .c9 [23,24,27] := by
  change corner 8 [23,24,27] ∈ family 8 27350347158519187 ∧ _
  have edge : corner 8 [23,24,27] = {4,6,7} := by decide +kernel
  rw [base_8_27350347158519187, edge]
  decide +kernel
private theorem m9_0 : MapOK .c9 ⟨251578825,3607389430744597176186659,[2,4,7,0,5,8,1,6,3]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,5,8,1,6,3]) ∧ relabel (permFn 8 [2,4,7,0,5,8,1,6,3]) (extend (family 8 27350347158519187) (pairFamily 8 251578825)) = family 9 3607389430744597176186659
  rw [base_8_27350347158519187,link_8_251578825_27350347158519187,base_9_3607389430744597176186659]
  decide +kernel
private theorem qs9 : ∀ q ∈ (stage .c9).model.clauses, CornerOK .c9 q :=
  (all_cons q9_0 (all_cons q9_1 (all_cons q9_2 (all_cons q9_3 (all_cons q9_4 (all_cons q9_5 (all_cons q9_6 (all_cons q9_7 (all_cons q9_8 (all_cons q9_9 (all_cons q9_10 (all_cons q9_11 (all_cons q9_12 (all_cons q9_13 (all_cons q9_14 (all_cons q9_15 (all_cons q9_16 (all_cons q9_17 (all_cons q9_18 (all_cons q9_19 (all_cons q9_20 (all_cons q9_21 (all_cons q9_22 (all_cons q9_23 (all_cons q9_24 (all_cons q9_25 (all_cons q9_26 (all_cons q9_27 (all_cons q9_28 (all_cons q9_29 (all_cons q9_30 (all_cons q9_31 (all_cons q9_32 (all_cons q9_33 (all_cons q9_34 (all_cons q9_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms9 : ∀ r ∈ (stage .c9).maps, MapOK .c9 r :=
  (all_cons m9_0 all_nil)
theorem result : Registered (stage .c9) := by
  refine ⟨shape8.1,shape8.2,?_,ms9⟩
  rw [← (LinkGeometry.checked .c9).2.2.1]
  exact qs9

#print axioms result
end FleetHelpers.RegisteredLinks.Check9
