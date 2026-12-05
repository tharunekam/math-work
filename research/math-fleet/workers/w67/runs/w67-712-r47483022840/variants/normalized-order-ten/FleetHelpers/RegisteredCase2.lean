import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks.Check2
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
private theorem base_7_1876655827 : family 7 1876655827 = {{0,1,2},{0,1,3},{0,1,6},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,6},{2,5,6}} := by decide +kernel
private theorem base_8_30738440985099171 : family 8 30738440985099171 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{0,5,7},{0,6,7},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,3,4},{1,3,5},{1,3,6},{1,3,7},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,6,7},{3,4,7},{3,5,7},{3,6,7},{4,5,7},{4,6,7}} := by decide +kernel
private theorem base_8_66767238002621347 : family 8 66767238002621347 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,4,7},{0,5,6},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,3,4},{1,3,5},{1,3,6},{1,3,7},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,6,7},{3,4,7},{3,5,7},{3,6,7},{4,5,7},{4,6,7},{5,6,7}} := by decide +kernel
private theorem base_8_27350347158519187 : family 8 27350347158519187 = {{0,1,2},{0,1,3},{0,1,6},{0,2,4},{0,2,5},{0,2,7},{0,3,4},{0,3,5},{0,3,6},{0,3,7},{0,4,5},{0,4,6},{0,5,6},{0,5,7},{0,6,7},{1,2,4},{1,2,5},{1,2,7},{1,3,4},{1,3,5},{1,3,7},{1,4,5},{1,4,6},{1,5,6},{1,5,7},{1,6,7},{2,3,4},{2,3,5},{2,3,6},{2,3,7},{2,4,6},{2,5,6},{2,6,7},{3,4,7},{4,5,7},{4,6,7}} := by decide +kernel
private theorem base_8_57735883567118771 : family 8 57735883567118771 = {{0,1,2},{0,1,3},{0,1,6},{0,1,7},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,4,7},{0,5,6},{0,5,7},{1,2,4},{1,2,5},{1,2,7},{1,3,4},{1,3,5},{1,3,7},{1,4,5},{1,4,6},{1,5,6},{1,6,7},{2,3,4},{2,3,5},{2,3,6},{2,4,6},{2,4,7},{2,5,6},{2,5,7},{3,4,7},{3,5,7},{3,6,7},{4,6,7},{5,6,7}} := by decide +kernel
private theorem link_7_839414_1876655827 : pairFamily 7 839414 = {{0,2},{0,3},{0,5},{0,6},{1,2},{1,3},{1,5},{1,6},{2,3},{2,6},{3,4},{4,5},{4,6}} := by decide +kernel
private theorem link_7_1396206_1876655827 : pairFamily 7 1396206 = {{0,2},{0,3},{0,4},{0,6},{1,2},{1,3},{1,4},{1,6},{2,3},{2,6},{3,5},{4,5},{5,6}} := by decide +kernel
private theorem link_7_1815769_1876655827 : pairFamily 7 1815769 = {{0,1},{0,4},{0,5},{1,2},{1,3},{1,6},{2,4},{2,5},{3,4},{3,5},{3,6},{4,6},{5,6}} := by decide +kernel
private theorem link_7_1946854_1876655827 : pairFamily 7 1946854 = {{0,2},{0,3},{0,6},{1,2},{1,3},{1,6},{2,4},{2,5},{3,4},{3,5},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_1952998_1876655827 : pairFamily 7 1952998 = {{0,2},{0,3},{0,6},{1,2},{1,3},{1,6},{2,3},{2,6},{3,4},{3,5},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2077894_1876655827 : pairFamily 7 2077894 = {{0,2},{0,3},{1,2},{1,3},{1,6},{2,4},{2,5},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2077897_1876655827 : pairFamily 7 2077897 = {{0,1},{0,4},{1,2},{1,3},{1,6},{2,4},{2,5},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2077905_1876655827 : pairFamily 7 2077905 = {{0,1},{0,5},{1,2},{1,3},{1,6},{2,4},{2,5},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2077922_1876655827 : pairFamily 7 2077922 = {{0,2},{0,6},{1,2},{1,3},{1,6},{2,4},{2,5},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem q2_0 : CornerOK .c2 [0,1,6] := by
  change corner 7 [0,1,6] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [0,1,6] = {0,1,2} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_1 : CornerOK .c2 [0,2,7] := by
  change corner 7 [0,2,7] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [0,2,7] = {0,1,3} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_2 : CornerOK .c2 [0,5,10] := by
  change corner 7 [0,5,10] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [0,5,10] = {0,1,6} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_3 : CornerOK .c2 [1,3,12] := by
  change corner 7 [1,3,12] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [1,3,12] = {0,2,4} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_4 : CornerOK .c2 [1,4,13] := by
  change corner 7 [1,4,13] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [1,4,13] = {0,2,5} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_5 : CornerOK .c2 [2,3,15] := by
  change corner 7 [2,3,15] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [2,3,15] = {0,3,4} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_6 : CornerOK .c2 [2,4,16] := by
  change corner 7 [2,4,16] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [2,4,16] = {0,3,5} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_7 : CornerOK .c2 [2,5,17] := by
  change corner 7 [2,5,17] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [2,5,17] = {0,3,6} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_8 : CornerOK .c2 [3,4,18] := by
  change corner 7 [3,4,18] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [3,4,18] = {0,4,5} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_9 : CornerOK .c2 [3,5,19] := by
  change corner 7 [3,5,19] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [3,5,19] = {0,4,6} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_10 : CornerOK .c2 [4,5,20] := by
  change corner 7 [4,5,20] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [4,5,20] = {0,5,6} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_11 : CornerOK .c2 [6,8,12] := by
  change corner 7 [6,8,12] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [6,8,12] = {1,2,4} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_12 : CornerOK .c2 [6,9,13] := by
  change corner 7 [6,9,13] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [6,9,13] = {1,2,5} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_13 : CornerOK .c2 [7,8,15] := by
  change corner 7 [7,8,15] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [7,8,15] = {1,3,4} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_14 : CornerOK .c2 [7,9,16] := by
  change corner 7 [7,9,16] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [7,9,16] = {1,3,5} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_15 : CornerOK .c2 [8,9,18] := by
  change corner 7 [8,9,18] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [8,9,18] = {1,4,5} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_16 : CornerOK .c2 [8,10,19] := by
  change corner 7 [8,10,19] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [8,10,19] = {1,4,6} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_17 : CornerOK .c2 [9,10,20] := by
  change corner 7 [9,10,20] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [9,10,20] = {1,5,6} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_18 : CornerOK .c2 [11,12,15] := by
  change corner 7 [11,12,15] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [11,12,15] = {2,3,4} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_19 : CornerOK .c2 [11,13,16] := by
  change corner 7 [11,13,16] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [11,13,16] = {2,3,5} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_20 : CornerOK .c2 [11,14,17] := by
  change corner 7 [11,14,17] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [11,14,17] = {2,3,6} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_21 : CornerOK .c2 [12,14,19] := by
  change corner 7 [12,14,19] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [12,14,19] = {2,4,6} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem q2_22 : CornerOK .c2 [13,14,20] := by
  change corner 7 [13,14,20] ∈ family 7 1876655827 ∧ _
  have edge : corner 7 [13,14,20] = {2,5,6} := by decide +kernel
  rw [base_7_1876655827, edge]
  decide +kernel
private theorem m2_0 : MapOK .c2 ⟨839414,27350347158519187,[0,1,2,3,4,5,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,4,5,6,7]) ∧ relabel (permFn 7 [0,1,2,3,4,5,6,7]) (extend (family 7 1876655827) (pairFamily 7 839414)) = family 8 27350347158519187
  rw [base_7_1876655827,link_7_839414_1876655827,base_8_27350347158519187]
  decide +kernel
private theorem m2_1 : MapOK .c2 ⟨1396206,27350347158519187,[0,1,2,3,5,4,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,5,4,6,7]) ∧ relabel (permFn 7 [0,1,2,3,5,4,6,7]) (extend (family 7 1876655827) (pairFamily 7 1396206)) = family 8 27350347158519187
  rw [base_7_1876655827,link_7_1396206_1876655827,base_8_27350347158519187]
  decide +kernel
private theorem m2_2 : MapOK .c2 ⟨1815769,57735883567118771,[0,1,2,3,4,5,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,4,5,6,7]) ∧ relabel (permFn 7 [0,1,2,3,4,5,6,7]) (extend (family 7 1876655827) (pairFamily 7 1815769)) = family 8 57735883567118771
  rw [base_7_1876655827,link_7_1815769_1876655827,base_8_57735883567118771]
  decide +kernel
private theorem m2_3 : MapOK .c2 ⟨1946854,66767238002621347,[4,5,1,0,2,3,7,6]⟩ := by
  change Function.Bijective (permFn 7 [4,5,1,0,2,3,7,6]) ∧ relabel (permFn 7 [4,5,1,0,2,3,7,6]) (extend (family 7 1876655827) (pairFamily 7 1946854)) = family 8 66767238002621347
  rw [base_7_1876655827,link_7_1946854_1876655827,base_8_66767238002621347]
  decide +kernel
private theorem m2_4 : MapOK .c2 ⟨1952998,57735883567118771,[0,7,1,4,3,6,5,2]⟩ := by
  change Function.Bijective (permFn 7 [0,7,1,4,3,6,5,2]) ∧ relabel (permFn 7 [0,7,1,4,3,6,5,2]) (extend (family 7 1876655827) (pairFamily 7 1952998)) = family 8 57735883567118771
  rw [base_7_1876655827,link_7_1952998_1876655827,base_8_57735883567118771]
  decide +kernel
private theorem m2_5 : MapOK .c2 ⟨2077894,30738440985099171,[5,4,1,0,2,3,7,6]⟩ := by
  change Function.Bijective (permFn 7 [5,4,1,0,2,3,7,6]) ∧ relabel (permFn 7 [5,4,1,0,2,3,7,6]) (extend (family 7 1876655827) (pairFamily 7 2077894)) = family 8 30738440985099171
  rw [base_7_1876655827,link_7_2077894_1876655827,base_8_30738440985099171]
  decide +kernel
private theorem m2_6 : MapOK .c2 ⟨2077897,27350347158519187,[3,2,5,4,0,1,7,6]⟩ := by
  change Function.Bijective (permFn 7 [3,2,5,4,0,1,7,6]) ∧ relabel (permFn 7 [3,2,5,4,0,1,7,6]) (extend (family 7 1876655827) (pairFamily 7 2077897)) = family 8 27350347158519187
  rw [base_7_1876655827,link_7_2077897_1876655827,base_8_27350347158519187]
  decide +kernel
private theorem m2_7 : MapOK .c2 ⟨2077905,27350347158519187,[3,2,5,4,1,0,7,6]⟩ := by
  change Function.Bijective (permFn 7 [3,2,5,4,1,0,7,6]) ∧ relabel (permFn 7 [3,2,5,4,1,0,7,6]) (extend (family 7 1876655827) (pairFamily 7 2077905)) = family 8 27350347158519187
  rw [base_7_1876655827,link_7_2077905_1876655827,base_8_27350347158519187]
  decide +kernel
private theorem m2_8 : MapOK .c2 ⟨2077922,30738440985099171,[5,4,1,7,2,3,0,6]⟩ := by
  change Function.Bijective (permFn 7 [5,4,1,7,2,3,0,6]) ∧ relabel (permFn 7 [5,4,1,7,2,3,0,6]) (extend (family 7 1876655827) (pairFamily 7 2077922)) = family 8 30738440985099171
  rw [base_7_1876655827,link_7_2077922_1876655827,base_8_30738440985099171]
  decide +kernel
private theorem qs2 : ∀ q ∈ (stage .c2).model.clauses, CornerOK .c2 q :=
  (all_cons q2_0 (all_cons q2_1 (all_cons q2_2 (all_cons q2_3 (all_cons q2_4 (all_cons q2_5 (all_cons q2_6 (all_cons q2_7 (all_cons q2_8 (all_cons q2_9 (all_cons q2_10 (all_cons q2_11 (all_cons q2_12 (all_cons q2_13 (all_cons q2_14 (all_cons q2_15 (all_cons q2_16 (all_cons q2_17 (all_cons q2_18 (all_cons q2_19 (all_cons q2_20 (all_cons q2_21 (all_cons q2_22 all_nil)))))))))))))))))))))))
private theorem ms2 : ∀ r ∈ (stage .c2).maps, MapOK .c2 r :=
  (all_cons m2_0 (all_cons m2_1 (all_cons m2_2 (all_cons m2_3 (all_cons m2_4 (all_cons m2_5 (all_cons m2_6 (all_cons m2_7 (all_cons m2_8 all_nil)))))))))
theorem result : Registered (stage .c2) := by
  refine ⟨shape7.1,shape7.2,?_,ms2⟩
  rw [← (LinkGeometry.checked .c2).2.2.1]
  exact qs2

#print axioms result
end FleetHelpers.RegisteredLinks.Check2
