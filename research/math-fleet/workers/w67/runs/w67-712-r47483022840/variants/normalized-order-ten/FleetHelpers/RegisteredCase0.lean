import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks.Check0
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

private theorem shape6 : (pairRows 6).Nodup ∧ (pairRows 6).toFinset = (Finset.univ : Finset (Fin 6)).powersetCard 2 := by decide +kernel
private theorem base_6_261091 : family 6 261091 = {{0,1,2},{0,1,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5}} := by decide +kernel
private theorem base_7_268402627 : family 7 268402627 = {{0,1,2},{0,1,3},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{1,2,4},{1,2,5},{1,2,6},{1,3,4},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6}} := by decide +kernel
private theorem base_7_1876655827 : family 7 1876655827 = {{0,1,2},{0,1,3},{0,1,6},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,6},{2,5,6}} := by decide +kernel
private theorem base_7_1878752963 : family 7 1878752963 = {{0,1,2},{0,1,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,6},{2,5,6}} := by decide +kernel
private theorem base_7_22798098131 : family 7 22798098131 = {{0,1,2},{0,1,3},{0,1,6},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,5,6},{1,2,4},{1,2,5},{1,2,6},{1,3,4},{1,3,5},{1,4,5},{1,4,6},{2,3,4},{2,3,5},{2,3,6},{2,5,6},{3,4,6},{4,5,6}} := by decide +kernel
private theorem link_6_1022_261091 : pairFamily 6 1022 = {{0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,4},{1,5},{2,3}} := by decide +kernel
private theorem link_6_3997_261091 : pairFamily 6 3997 = {{0,1},{0,3},{0,4},{0,5},{1,4},{1,5},{2,3},{2,4},{2,5}} := by decide +kernel
private theorem link_6_4057_261091 : pairFamily 6 4057 = {{0,1},{0,4},{0,5},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5}} := by decide +kernel
private theorem link_6_4060_261091 : pairFamily 6 4060 = {{0,3},{0,4},{0,5},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5}} := by decide +kernel
private theorem link_6_13211_261091 : pairFamily 6 13211 = {{0,1},{0,2},{0,4},{0,5},{1,4},{1,5},{2,3},{3,4},{3,5}} := by decide +kernel
private theorem link_6_13241_261091 : pairFamily 6 13241 = {{0,1},{0,4},{0,5},{1,2},{1,4},{1,5},{2,3},{3,4},{3,5}} := by decide +kernel
private theorem link_6_13242_261091 : pairFamily 6 13242 = {{0,2},{0,4},{0,5},{1,2},{1,4},{1,5},{2,3},{3,4},{3,5}} := by decide +kernel
private theorem link_6_15481_261091 : pairFamily 6 15481 = {{0,1},{0,4},{0,5},{1,2},{1,3},{2,4},{2,5},{3,4},{3,5}} := by decide +kernel
private theorem link_6_15751_261091 : pairFamily 6 15751 = {{0,1},{0,2},{0,3},{1,4},{1,5},{2,4},{2,5},{3,4},{3,5}} := by decide +kernel
private theorem link_6_15769_261091 : pairFamily 6 15769 = {{0,1},{0,4},{0,5},{1,4},{1,5},{2,4},{2,5},{3,4},{3,5}} := by decide +kernel
private theorem link_6_18294_261091 : pairFamily 6 18294 = {{0,2},{0,3},{0,5},{1,2},{1,3},{1,5},{2,3},{2,4},{4,5}} := by decide +kernel
private theorem link_6_19182_261091 : pairFamily 6 19182 = {{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,5},{4,5}} := by decide +kernel
private theorem link_6_21366_261091 : pairFamily 6 21366 = {{0,2},{0,3},{0,5},{1,2},{1,3},{1,5},{2,3},{3,4},{4,5}} := by decide +kernel
private theorem link_6_21878_261091 : pairFamily 6 21878 = {{0,2},{0,3},{0,5},{1,2},{1,3},{1,5},{2,4},{3,4},{4,5}} := by decide +kernel
private theorem link_6_23221_261091 : pairFamily 6 23221 = {{0,1},{0,3},{0,5},{1,2},{1,4},{2,3},{2,5},{3,4},{4,5}} := by decide +kernel
private theorem link_6_23371_261091 : pairFamily 6 23371 = {{0,1},{0,2},{0,4},{1,3},{1,5},{2,3},{2,5},{3,4},{4,5}} := by decide +kernel
private theorem link_6_25326_261091 : pairFamily 6 25326 = {{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{3,5},{4,5}} := by decide +kernel
private theorem link_6_26323_261091 : pairFamily 6 26323 = {{0,1},{0,2},{0,5},{1,3},{1,4},{2,3},{2,4},{3,5},{4,5}} := by decide +kernel
private theorem link_6_26413_261091 : pairFamily 6 26413 = {{0,1},{0,3},{0,4},{1,2},{1,5},{2,3},{2,4},{3,5},{4,5}} := by decide +kernel
private theorem link_6_26862_261091 : pairFamily 6 26862 = {{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,5},{3,5},{4,5}} := by decide +kernel
private theorem link_6_31846_261091 : pairFamily 6 31846 = {{0,2},{0,3},{1,2},{1,3},{2,4},{2,5},{3,4},{3,5},{4,5}} := by decide +kernel
private theorem link_6_31849_261091 : pairFamily 6 31849 = {{0,1},{0,4},{1,2},{1,3},{2,4},{2,5},{3,4},{3,5},{4,5}} := by decide +kernel
private theorem link_6_31857_261091 : pairFamily 6 31857 = {{0,1},{0,5},{1,2},{1,3},{2,4},{2,5},{3,4},{3,5},{4,5}} := by decide +kernel
private theorem link_6_31879_261091 : pairFamily 6 31879 = {{0,1},{0,2},{0,3},{1,4},{2,4},{2,5},{3,4},{3,5},{4,5}} := by decide +kernel
private theorem link_6_32007_261091 : pairFamily 6 32007 = {{0,1},{0,2},{0,3},{1,5},{2,4},{2,5},{3,4},{3,5},{4,5}} := by decide +kernel
private theorem q0_0 : CornerOK .c0 [0,1,5] := by
  change corner 6 [0,1,5] ∈ family 6 261091 ∧ _
  have edge : corner 6 [0,1,5] = {0,1,2} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_1 : CornerOK .c0 [0,2,6] := by
  change corner 6 [0,2,6] ∈ family 6 261091 ∧ _
  have edge : corner 6 [0,2,6] = {0,1,3} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_2 : CornerOK .c0 [1,3,10] := by
  change corner 6 [1,3,10] ∈ family 6 261091 ∧ _
  have edge : corner 6 [1,3,10] = {0,2,4} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_3 : CornerOK .c0 [1,4,11] := by
  change corner 6 [1,4,11] ∈ family 6 261091 ∧ _
  have edge : corner 6 [1,4,11] = {0,2,5} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_4 : CornerOK .c0 [2,3,12] := by
  change corner 6 [2,3,12] ∈ family 6 261091 ∧ _
  have edge : corner 6 [2,3,12] = {0,3,4} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_5 : CornerOK .c0 [2,4,13] := by
  change corner 6 [2,4,13] ∈ family 6 261091 ∧ _
  have edge : corner 6 [2,4,13] = {0,3,5} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_6 : CornerOK .c0 [3,4,14] := by
  change corner 6 [3,4,14] ∈ family 6 261091 ∧ _
  have edge : corner 6 [3,4,14] = {0,4,5} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_7 : CornerOK .c0 [5,7,10] := by
  change corner 6 [5,7,10] ∈ family 6 261091 ∧ _
  have edge : corner 6 [5,7,10] = {1,2,4} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_8 : CornerOK .c0 [5,8,11] := by
  change corner 6 [5,8,11] ∈ family 6 261091 ∧ _
  have edge : corner 6 [5,8,11] = {1,2,5} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_9 : CornerOK .c0 [6,7,12] := by
  change corner 6 [6,7,12] ∈ family 6 261091 ∧ _
  have edge : corner 6 [6,7,12] = {1,3,4} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_10 : CornerOK .c0 [6,8,13] := by
  change corner 6 [6,8,13] ∈ family 6 261091 ∧ _
  have edge : corner 6 [6,8,13] = {1,3,5} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_11 : CornerOK .c0 [7,8,14] := by
  change corner 6 [7,8,14] ∈ family 6 261091 ∧ _
  have edge : corner 6 [7,8,14] = {1,4,5} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_12 : CornerOK .c0 [9,10,12] := by
  change corner 6 [9,10,12] ∈ family 6 261091 ∧ _
  have edge : corner 6 [9,10,12] = {2,3,4} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem q0_13 : CornerOK .c0 [9,11,13] := by
  change corner 6 [9,11,13] ∈ family 6 261091 ∧ _
  have edge : corner 6 [9,11,13] = {2,3,5} := by decide +kernel
  rw [base_6_261091, edge]
  decide +kernel
private theorem m0_0 : MapOK .c0 ⟨1022,268402627,[0,1,2,3,4,5,6]⟩ := by
  change Function.Bijective (permFn 6 [0,1,2,3,4,5,6]) ∧ relabel (permFn 6 [0,1,2,3,4,5,6]) (extend (family 6 261091) (pairFamily 6 1022)) = family 7 268402627
  rw [base_6_261091,link_6_1022_261091,base_7_268402627]
  decide +kernel
private theorem m0_1 : MapOK .c0 ⟨3997,1876655827,[0,1,2,3,4,5,6]⟩ := by
  change Function.Bijective (permFn 6 [0,1,2,3,4,5,6]) ∧ relabel (permFn 6 [0,1,2,3,4,5,6]) (extend (family 6 261091) (pairFamily 6 3997)) = family 7 1876655827
  rw [base_6_261091,link_6_3997_261091,base_7_1876655827]
  decide +kernel
private theorem m0_2 : MapOK .c0 ⟨4057,1876655827,[1,0,2,3,4,5,6]⟩ := by
  change Function.Bijective (permFn 6 [1,0,2,3,4,5,6]) ∧ relabel (permFn 6 [1,0,2,3,4,5,6]) (extend (family 6 261091) (pairFamily 6 4057)) = family 7 1876655827
  rw [base_6_261091,link_6_4057_261091,base_7_1876655827]
  decide +kernel
private theorem m0_3 : MapOK .c0 ⟨4060,1878752963,[0,1,2,3,4,5,6]⟩ := by
  change Function.Bijective (permFn 6 [0,1,2,3,4,5,6]) ∧ relabel (permFn 6 [0,1,2,3,4,5,6]) (extend (family 6 261091) (pairFamily 6 4060)) = family 7 1878752963
  rw [base_6_261091,link_6_4060_261091,base_7_1878752963]
  decide +kernel
private theorem m0_4 : MapOK .c0 ⟨13211,1876655827,[0,1,3,2,4,5,6]⟩ := by
  change Function.Bijective (permFn 6 [0,1,3,2,4,5,6]) ∧ relabel (permFn 6 [0,1,3,2,4,5,6]) (extend (family 6 261091) (pairFamily 6 13211)) = family 7 1876655827
  rw [base_6_261091,link_6_13211_261091,base_7_1876655827]
  decide +kernel
private theorem m0_5 : MapOK .c0 ⟨13241,1876655827,[1,0,3,2,4,5,6]⟩ := by
  change Function.Bijective (permFn 6 [1,0,3,2,4,5,6]) ∧ relabel (permFn 6 [1,0,3,2,4,5,6]) (extend (family 6 261091) (pairFamily 6 13241)) = family 7 1876655827
  rw [base_6_261091,link_6_13241_261091,base_7_1876655827]
  decide +kernel
private theorem m0_6 : MapOK .c0 ⟨13242,1878752963,[0,1,3,2,4,5,6]⟩ := by
  change Function.Bijective (permFn 6 [0,1,3,2,4,5,6]) ∧ relabel (permFn 6 [0,1,3,2,4,5,6]) (extend (family 6 261091) (pairFamily 6 13242)) = family 7 1878752963
  rw [base_6_261091,link_6_13242_261091,base_7_1878752963]
  decide +kernel
private theorem m0_7 : MapOK .c0 ⟨15481,1878752963,[3,2,4,5,0,1,6]⟩ := by
  change Function.Bijective (permFn 6 [3,2,4,5,0,1,6]) ∧ relabel (permFn 6 [3,2,4,5,0,1,6]) (extend (family 6 261091) (pairFamily 6 15481)) = family 7 1878752963
  rw [base_6_261091,link_6_15481_261091,base_7_1878752963]
  decide +kernel
private theorem m0_8 : MapOK .c0 ⟨15751,1878752963,[2,3,4,5,0,1,6]⟩ := by
  change Function.Bijective (permFn 6 [2,3,4,5,0,1,6]) ∧ relabel (permFn 6 [2,3,4,5,0,1,6]) (extend (family 6 261091) (pairFamily 6 15751)) = family 7 1878752963
  rw [base_6_261091,link_6_15751_261091,base_7_1878752963]
  decide +kernel
private theorem m0_9 : MapOK .c0 ⟨15769,268402627,[2,3,4,5,0,1,6]⟩ := by
  change Function.Bijective (permFn 6 [2,3,4,5,0,1,6]) ∧ relabel (permFn 6 [2,3,4,5,0,1,6]) (extend (family 6 261091) (pairFamily 6 15769)) = family 7 268402627
  rw [base_6_261091,link_6_15769_261091,base_7_268402627]
  decide +kernel
private theorem m0_10 : MapOK .c0 ⟨18294,1876655827,[4,5,0,1,3,2,6]⟩ := by
  change Function.Bijective (permFn 6 [4,5,0,1,3,2,6]) ∧ relabel (permFn 6 [4,5,0,1,3,2,6]) (extend (family 6 261091) (pairFamily 6 18294)) = family 7 1876655827
  rw [base_6_261091,link_6_18294_261091,base_7_1876655827]
  decide +kernel
private theorem m0_11 : MapOK .c0 ⟨19182,1876655827,[4,5,0,1,2,3,6]⟩ := by
  change Function.Bijective (permFn 6 [4,5,0,1,2,3,6]) ∧ relabel (permFn 6 [4,5,0,1,2,3,6]) (extend (family 6 261091) (pairFamily 6 19182)) = family 7 1876655827
  rw [base_6_261091,link_6_19182_261091,base_7_1876655827]
  decide +kernel
private theorem m0_12 : MapOK .c0 ⟨21366,1876655827,[4,5,1,0,3,2,6]⟩ := by
  change Function.Bijective (permFn 6 [4,5,1,0,3,2,6]) ∧ relabel (permFn 6 [4,5,1,0,3,2,6]) (extend (family 6 261091) (pairFamily 6 21366)) = family 7 1876655827
  rw [base_6_261091,link_6_21366_261091,base_7_1876655827]
  decide +kernel
private theorem m0_13 : MapOK .c0 ⟨21878,1878752963,[4,5,0,1,3,2,6]⟩ := by
  change Function.Bijective (permFn 6 [4,5,0,1,3,2,6]) ∧ relabel (permFn 6 [4,5,0,1,3,2,6]) (extend (family 6 261091) (pairFamily 6 21878)) = family 7 1878752963
  rw [base_6_261091,link_6_21878_261091,base_7_1878752963]
  decide +kernel
private theorem m0_14 : MapOK .c0 ⟨23221,22798098131,[0,1,2,3,4,5,6]⟩ := by
  change Function.Bijective (permFn 6 [0,1,2,3,4,5,6]) ∧ relabel (permFn 6 [0,1,2,3,4,5,6]) (extend (family 6 261091) (pairFamily 6 23221)) = family 7 22798098131
  rw [base_6_261091,link_6_23221_261091,base_7_22798098131]
  decide +kernel
private theorem m0_15 : MapOK .c0 ⟨23371,22798098131,[0,1,3,2,5,4,6]⟩ := by
  change Function.Bijective (permFn 6 [0,1,3,2,5,4,6]) ∧ relabel (permFn 6 [0,1,3,2,5,4,6]) (extend (family 6 261091) (pairFamily 6 23371)) = family 7 22798098131
  rw [base_6_261091,link_6_23371_261091,base_7_22798098131]
  decide +kernel
private theorem m0_16 : MapOK .c0 ⟨25326,1876655827,[4,5,1,0,2,3,6]⟩ := by
  change Function.Bijective (permFn 6 [4,5,1,0,2,3,6]) ∧ relabel (permFn 6 [4,5,1,0,2,3,6]) (extend (family 6 261091) (pairFamily 6 25326)) = family 7 1876655827
  rw [base_6_261091,link_6_25326_261091,base_7_1876655827]
  decide +kernel
private theorem m0_17 : MapOK .c0 ⟨26323,22798098131,[0,1,3,2,4,5,6]⟩ := by
  change Function.Bijective (permFn 6 [0,1,3,2,4,5,6]) ∧ relabel (permFn 6 [0,1,3,2,4,5,6]) (extend (family 6 261091) (pairFamily 6 26323)) = family 7 22798098131
  rw [base_6_261091,link_6_26323_261091,base_7_22798098131]
  decide +kernel
private theorem m0_18 : MapOK .c0 ⟨26413,22798098131,[0,1,2,3,5,4,6]⟩ := by
  change Function.Bijective (permFn 6 [0,1,2,3,5,4,6]) ∧ relabel (permFn 6 [0,1,2,3,5,4,6]) (extend (family 6 261091) (pairFamily 6 26413)) = family 7 22798098131
  rw [base_6_261091,link_6_26413_261091,base_7_22798098131]
  decide +kernel
private theorem m0_19 : MapOK .c0 ⟨26862,1878752963,[4,5,0,1,2,3,6]⟩ := by
  change Function.Bijective (permFn 6 [4,5,0,1,2,3,6]) ∧ relabel (permFn 6 [4,5,0,1,2,3,6]) (extend (family 6 261091) (pairFamily 6 26862)) = family 7 1878752963
  rw [base_6_261091,link_6_26862_261091,base_7_1878752963]
  decide +kernel
private theorem m0_20 : MapOK .c0 ⟨31846,268402627,[4,5,0,1,2,3,6]⟩ := by
  change Function.Bijective (permFn 6 [4,5,0,1,2,3,6]) ∧ relabel (permFn 6 [4,5,0,1,2,3,6]) (extend (family 6 261091) (pairFamily 6 31846)) = family 7 268402627
  rw [base_6_261091,link_6_31846_261091,base_7_268402627]
  decide +kernel
private theorem m0_21 : MapOK .c0 ⟨31849,1876655827,[3,2,4,5,0,1,6]⟩ := by
  change Function.Bijective (permFn 6 [3,2,4,5,0,1,6]) ∧ relabel (permFn 6 [3,2,4,5,0,1,6]) (extend (family 6 261091) (pairFamily 6 31849)) = family 7 1876655827
  rw [base_6_261091,link_6_31849_261091,base_7_1876655827]
  decide +kernel
private theorem m0_22 : MapOK .c0 ⟨31857,1876655827,[3,2,4,5,1,0,6]⟩ := by
  change Function.Bijective (permFn 6 [3,2,4,5,1,0,6]) ∧ relabel (permFn 6 [3,2,4,5,1,0,6]) (extend (family 6 261091) (pairFamily 6 31857)) = family 7 1876655827
  rw [base_6_261091,link_6_31857_261091,base_7_1876655827]
  decide +kernel
private theorem m0_23 : MapOK .c0 ⟨31879,1876655827,[2,3,4,5,0,1,6]⟩ := by
  change Function.Bijective (permFn 6 [2,3,4,5,0,1,6]) ∧ relabel (permFn 6 [2,3,4,5,0,1,6]) (extend (family 6 261091) (pairFamily 6 31879)) = family 7 1876655827
  rw [base_6_261091,link_6_31879_261091,base_7_1876655827]
  decide +kernel
private theorem m0_24 : MapOK .c0 ⟨32007,1876655827,[2,3,4,5,1,0,6]⟩ := by
  change Function.Bijective (permFn 6 [2,3,4,5,1,0,6]) ∧ relabel (permFn 6 [2,3,4,5,1,0,6]) (extend (family 6 261091) (pairFamily 6 32007)) = family 7 1876655827
  rw [base_6_261091,link_6_32007_261091,base_7_1876655827]
  decide +kernel
private theorem qs0 : ∀ q ∈ (stage .c0).model.clauses, CornerOK .c0 q :=
  (all_cons q0_0 (all_cons q0_1 (all_cons q0_2 (all_cons q0_3 (all_cons q0_4 (all_cons q0_5 (all_cons q0_6 (all_cons q0_7 (all_cons q0_8 (all_cons q0_9 (all_cons q0_10 (all_cons q0_11 (all_cons q0_12 (all_cons q0_13 all_nil))))))))))))))
private theorem ms0 : ∀ r ∈ (stage .c0).maps, MapOK .c0 r :=
  (all_cons m0_0 (all_cons m0_1 (all_cons m0_2 (all_cons m0_3 (all_cons m0_4 (all_cons m0_5 (all_cons m0_6 (all_cons m0_7 (all_cons m0_8 (all_cons m0_9 (all_cons m0_10 (all_cons m0_11 (all_cons m0_12 (all_cons m0_13 (all_cons m0_14 (all_cons m0_15 (all_cons m0_16 (all_cons m0_17 (all_cons m0_18 (all_cons m0_19 (all_cons m0_20 (all_cons m0_21 (all_cons m0_22 (all_cons m0_23 (all_cons m0_24 all_nil)))))))))))))))))))))))))
theorem result : Registered (stage .c0) := by
  refine ⟨shape6.1,shape6.2,?_,ms0⟩
  rw [← (LinkGeometry.checked .c0).2.2.1]
  exact qs0

#print axioms result
end FleetHelpers.RegisteredLinks.Check0
