import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks.Check1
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
private theorem base_7_268402627 : family 7 268402627 = {{0,1,2},{0,1,3},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{1,2,4},{1,2,5},{1,2,6},{1,3,4},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6}} := by decide +kernel
private theorem base_8_3716898485156771 : family 8 3716898485156771 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,4,7},{0,5,6},{0,5,7},{0,6,7},{1,2,4},{1,2,5},{1,2,6},{1,3,4},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{1,4,7},{1,5,6},{1,5,7},{1,6,7},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,6,7},{3,4,7},{3,5,7},{3,6,7}} := by decide +kernel
private theorem base_8_30738440985099171 : family 8 30738440985099171 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{0,5,7},{0,6,7},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,3,4},{1,3,5},{1,3,6},{1,3,7},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,6,7},{3,4,7},{3,5,7},{3,6,7},{4,5,7},{4,6,7}} := by decide +kernel
private theorem base_8_30738491954281379 : family 8 30738491954281379 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{0,5,7},{0,6,7},{1,2,4},{1,2,5},{1,2,6},{1,3,4},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{1,5,6},{1,5,7},{1,6,7},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,6,7},{3,4,7},{3,5,7},{3,6,7},{4,5,7},{4,6,7}} := by decide +kernel
private theorem base_8_66767238002621347 : family 8 66767238002621347 = {{0,1,2},{0,1,3},{0,1,7},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,4,7},{0,5,6},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,3,4},{1,3,5},{1,3,6},{1,3,7},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,7},{2,5,7},{2,6,7},{3,4,7},{3,5,7},{3,6,7},{4,5,7},{4,6,7},{5,6,7}} := by decide +kernel
private theorem link_7_259897_268402627 : pairFamily 7 259897 = {{0,1},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6}} := by decide +kernel
private theorem link_7_1044721_268402627 : pairFamily 7 1044721 = {{0,1},{0,5},{0,6},{1,2},{1,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6}} := by decide +kernel
private theorem link_7_1046023_268402627 : pairFamily 7 1046023 = {{0,1},{0,2},{0,3},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6}} := by decide +kernel
private theorem link_7_1046065_268402627 : pairFamily 7 1046065 = {{0,1},{0,5},{0,6},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6}} := by decide +kernel
private theorem link_7_1569001_268402627 : pairFamily 7 1569001 = {{0,1},{0,4},{0,6},{1,2},{1,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{5,6}} := by decide +kernel
private theorem link_7_1570055_268402627 : pairFamily 7 1570055 = {{0,1},{0,2},{0,3},{1,4},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{5,6}} := by decide +kernel
private theorem link_7_1570089_268402627 : pairFamily 7 1570089 = {{0,1},{0,4},{0,6},{1,4},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{5,6}} := by decide +kernel
private theorem link_7_1831129_268402627 : pairFamily 7 1831129 = {{0,1},{0,4},{0,5},{1,2},{1,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{5,6}} := by decide +kernel
private theorem link_7_1831687_268402627 : pairFamily 7 1831687 = {{0,1},{0,2},{0,3},{1,4},{1,5},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{5,6}} := by decide +kernel
private theorem link_7_1831705_268402627 : pairFamily 7 1831705 = {{0,1},{0,4},{0,5},{1,4},{1,5},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{5,6}} := by decide +kernel
private theorem link_7_1946854_268402627 : pairFamily 7 1946854 = {{0,2},{0,3},{0,6},{1,2},{1,3},{1,6},{2,4},{2,5},{3,4},{3,5},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2020054_268402627 : pairFamily 7 2020054 = {{0,2},{0,3},{0,5},{1,2},{1,3},{1,5},{2,4},{2,6},{3,4},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2056654_268402627 : pairFamily 7 2056654 = {{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2093254_268402627 : pairFamily 7 2093254 = {{0,2},{0,3},{1,2},{1,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2093257_268402627 : pairFamily 7 2093257 = {{0,1},{0,4},{1,2},{1,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2093265_268402627 : pairFamily 7 2093265 = {{0,1},{0,5},{1,2},{1,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2093281_268402627 : pairFamily 7 2093281 = {{0,1},{0,6},{1,2},{1,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2093319_268402627 : pairFamily 7 2093319 = {{0,1},{0,2},{0,3},{1,4},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2093575_268402627 : pairFamily 7 2093575 = {{0,1},{0,2},{0,3},{1,5},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem link_7_2094087_268402627 : pairFamily 7 2094087 = {{0,1},{0,2},{0,3},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}} := by decide +kernel
private theorem q1_0 : CornerOK .c1 [0,1,6] := by
  change corner 7 [0,1,6] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [0,1,6] = {0,1,2} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_1 : CornerOK .c1 [0,2,7] := by
  change corner 7 [0,2,7] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [0,2,7] = {0,1,3} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_2 : CornerOK .c1 [1,3,12] := by
  change corner 7 [1,3,12] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [1,3,12] = {0,2,4} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_3 : CornerOK .c1 [1,4,13] := by
  change corner 7 [1,4,13] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [1,4,13] = {0,2,5} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_4 : CornerOK .c1 [1,5,14] := by
  change corner 7 [1,5,14] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [1,5,14] = {0,2,6} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_5 : CornerOK .c1 [2,3,15] := by
  change corner 7 [2,3,15] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [2,3,15] = {0,3,4} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_6 : CornerOK .c1 [2,4,16] := by
  change corner 7 [2,4,16] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [2,4,16] = {0,3,5} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_7 : CornerOK .c1 [2,5,17] := by
  change corner 7 [2,5,17] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [2,5,17] = {0,3,6} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_8 : CornerOK .c1 [3,4,18] := by
  change corner 7 [3,4,18] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [3,4,18] = {0,4,5} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_9 : CornerOK .c1 [3,5,19] := by
  change corner 7 [3,5,19] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [3,5,19] = {0,4,6} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_10 : CornerOK .c1 [4,5,20] := by
  change corner 7 [4,5,20] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [4,5,20] = {0,5,6} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_11 : CornerOK .c1 [6,8,12] := by
  change corner 7 [6,8,12] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [6,8,12] = {1,2,4} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_12 : CornerOK .c1 [6,9,13] := by
  change corner 7 [6,9,13] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [6,9,13] = {1,2,5} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_13 : CornerOK .c1 [6,10,14] := by
  change corner 7 [6,10,14] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [6,10,14] = {1,2,6} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_14 : CornerOK .c1 [7,8,15] := by
  change corner 7 [7,8,15] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [7,8,15] = {1,3,4} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_15 : CornerOK .c1 [7,9,16] := by
  change corner 7 [7,9,16] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [7,9,16] = {1,3,5} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_16 : CornerOK .c1 [7,10,17] := by
  change corner 7 [7,10,17] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [7,10,17] = {1,3,6} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_17 : CornerOK .c1 [8,9,18] := by
  change corner 7 [8,9,18] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [8,9,18] = {1,4,5} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_18 : CornerOK .c1 [8,10,19] := by
  change corner 7 [8,10,19] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [8,10,19] = {1,4,6} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_19 : CornerOK .c1 [9,10,20] := by
  change corner 7 [9,10,20] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [9,10,20] = {1,5,6} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_20 : CornerOK .c1 [11,12,15] := by
  change corner 7 [11,12,15] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [11,12,15] = {2,3,4} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_21 : CornerOK .c1 [11,13,16] := by
  change corner 7 [11,13,16] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [11,13,16] = {2,3,5} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem q1_22 : CornerOK .c1 [11,14,17] := by
  change corner 7 [11,14,17] ∈ family 7 268402627 ∧ _
  have edge : corner 7 [11,14,17] = {2,3,6} := by decide +kernel
  rw [base_7_268402627, edge]
  decide +kernel
private theorem m1_0 : MapOK .c1 ⟨259897,3716898485156771,[0,1,2,3,4,5,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,4,5,6,7]) ∧ relabel (permFn 7 [0,1,2,3,4,5,6,7]) (extend (family 7 268402627) (pairFamily 7 259897)) = family 8 3716898485156771
  rw [base_7_268402627,link_7_259897_268402627,base_8_3716898485156771]
  decide +kernel
private theorem m1_1 : MapOK .c1 ⟨1044721,30738440985099171,[0,1,2,3,4,5,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,4,5,6,7]) ∧ relabel (permFn 7 [0,1,2,3,4,5,6,7]) (extend (family 7 268402627) (pairFamily 7 1044721)) = family 8 30738440985099171
  rw [base_7_268402627,link_7_1044721_268402627,base_8_30738440985099171]
  decide +kernel
private theorem m1_2 : MapOK .c1 ⟨1046023,30738440985099171,[1,0,2,3,4,5,6,7]⟩ := by
  change Function.Bijective (permFn 7 [1,0,2,3,4,5,6,7]) ∧ relabel (permFn 7 [1,0,2,3,4,5,6,7]) (extend (family 7 268402627) (pairFamily 7 1046023)) = family 8 30738440985099171
  rw [base_7_268402627,link_7_1046023_268402627,base_8_30738440985099171]
  decide +kernel
private theorem m1_3 : MapOK .c1 ⟨1046065,30738491954281379,[0,1,2,3,4,5,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,4,5,6,7]) ∧ relabel (permFn 7 [0,1,2,3,4,5,6,7]) (extend (family 7 268402627) (pairFamily 7 1046065)) = family 8 30738491954281379
  rw [base_7_268402627,link_7_1046065_268402627,base_8_30738491954281379]
  decide +kernel
private theorem m1_4 : MapOK .c1 ⟨1569001,30738440985099171,[0,1,2,3,5,4,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,5,4,6,7]) ∧ relabel (permFn 7 [0,1,2,3,5,4,6,7]) (extend (family 7 268402627) (pairFamily 7 1569001)) = family 8 30738440985099171
  rw [base_7_268402627,link_7_1569001_268402627,base_8_30738440985099171]
  decide +kernel
private theorem m1_5 : MapOK .c1 ⟨1570055,30738440985099171,[1,0,2,3,5,4,6,7]⟩ := by
  change Function.Bijective (permFn 7 [1,0,2,3,5,4,6,7]) ∧ relabel (permFn 7 [1,0,2,3,5,4,6,7]) (extend (family 7 268402627) (pairFamily 7 1570055)) = family 8 30738440985099171
  rw [base_7_268402627,link_7_1570055_268402627,base_8_30738440985099171]
  decide +kernel
private theorem m1_6 : MapOK .c1 ⟨1570089,30738491954281379,[0,1,2,3,5,4,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,5,4,6,7]) ∧ relabel (permFn 7 [0,1,2,3,5,4,6,7]) (extend (family 7 268402627) (pairFamily 7 1570089)) = family 8 30738491954281379
  rw [base_7_268402627,link_7_1570089_268402627,base_8_30738491954281379]
  decide +kernel
private theorem m1_7 : MapOK .c1 ⟨1831129,30738440985099171,[0,1,2,3,5,6,4,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,5,6,4,7]) ∧ relabel (permFn 7 [0,1,2,3,5,6,4,7]) (extend (family 7 268402627) (pairFamily 7 1831129)) = family 8 30738440985099171
  rw [base_7_268402627,link_7_1831129_268402627,base_8_30738440985099171]
  decide +kernel
private theorem m1_8 : MapOK .c1 ⟨1831687,30738440985099171,[1,0,2,3,5,6,4,7]⟩ := by
  change Function.Bijective (permFn 7 [1,0,2,3,5,6,4,7]) ∧ relabel (permFn 7 [1,0,2,3,5,6,4,7]) (extend (family 7 268402627) (pairFamily 7 1831687)) = family 8 30738440985099171
  rw [base_7_268402627,link_7_1831687_268402627,base_8_30738440985099171]
  decide +kernel
private theorem m1_9 : MapOK .c1 ⟨1831705,30738491954281379,[0,1,2,3,5,6,4,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,5,6,4,7]) ∧ relabel (permFn 7 [0,1,2,3,5,6,4,7]) (extend (family 7 268402627) (pairFamily 7 1831705)) = family 8 30738491954281379
  rw [base_7_268402627,link_7_1831705_268402627,base_8_30738491954281379]
  decide +kernel
private theorem m1_10 : MapOK .c1 ⟨1946854,30738491954281379,[5,6,0,1,2,3,7,4]⟩ := by
  change Function.Bijective (permFn 7 [5,6,0,1,2,3,7,4]) ∧ relabel (permFn 7 [5,6,0,1,2,3,7,4]) (extend (family 7 268402627) (pairFamily 7 1946854)) = family 8 30738491954281379
  rw [base_7_268402627,link_7_1946854_268402627,base_8_30738491954281379]
  decide +kernel
private theorem m1_11 : MapOK .c1 ⟨2020054,30738491954281379,[5,6,0,1,2,7,3,4]⟩ := by
  change Function.Bijective (permFn 7 [5,6,0,1,2,7,3,4]) ∧ relabel (permFn 7 [5,6,0,1,2,7,3,4]) (extend (family 7 268402627) (pairFamily 7 2020054)) = family 8 30738491954281379
  rw [base_7_268402627,link_7_2020054_268402627,base_8_30738491954281379]
  decide +kernel
private theorem m1_12 : MapOK .c1 ⟨2056654,30738491954281379,[5,6,0,1,7,2,3,4]⟩ := by
  change Function.Bijective (permFn 7 [5,6,0,1,7,2,3,4]) ∧ relabel (permFn 7 [5,6,0,1,7,2,3,4]) (extend (family 7 268402627) (pairFamily 7 2056654)) = family 8 30738491954281379
  rw [base_7_268402627,link_7_2056654_268402627,base_8_30738491954281379]
  decide +kernel
private theorem m1_13 : MapOK .c1 ⟨2093254,3716898485156771,[4,5,0,1,2,3,7,6]⟩ := by
  change Function.Bijective (permFn 7 [4,5,0,1,2,3,7,6]) ∧ relabel (permFn 7 [4,5,0,1,2,3,7,6]) (extend (family 7 268402627) (pairFamily 7 2093254)) = family 8 3716898485156771
  rw [base_7_268402627,link_7_2093254_268402627,base_8_3716898485156771]
  decide +kernel
private theorem m1_14 : MapOK .c1 ⟨2093257,66767238002621347,[0,1,2,3,4,5,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,4,5,6,7]) ∧ relabel (permFn 7 [0,1,2,3,4,5,6,7]) (extend (family 7 268402627) (pairFamily 7 2093257)) = family 8 66767238002621347
  rw [base_7_268402627,link_7_2093257_268402627,base_8_66767238002621347]
  decide +kernel
private theorem m1_15 : MapOK .c1 ⟨2093265,66767238002621347,[0,1,2,3,5,4,6,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,5,4,6,7]) ∧ relabel (permFn 7 [0,1,2,3,5,4,6,7]) (extend (family 7 268402627) (pairFamily 7 2093265)) = family 8 66767238002621347
  rw [base_7_268402627,link_7_2093265_268402627,base_8_66767238002621347]
  decide +kernel
private theorem m1_16 : MapOK .c1 ⟨2093281,66767238002621347,[0,1,2,3,5,6,4,7]⟩ := by
  change Function.Bijective (permFn 7 [0,1,2,3,5,6,4,7]) ∧ relabel (permFn 7 [0,1,2,3,5,6,4,7]) (extend (family 7 268402627) (pairFamily 7 2093281)) = family 8 66767238002621347
  rw [base_7_268402627,link_7_2093281_268402627,base_8_66767238002621347]
  decide +kernel
private theorem m1_17 : MapOK .c1 ⟨2093319,66767238002621347,[1,0,2,3,4,5,6,7]⟩ := by
  change Function.Bijective (permFn 7 [1,0,2,3,4,5,6,7]) ∧ relabel (permFn 7 [1,0,2,3,4,5,6,7]) (extend (family 7 268402627) (pairFamily 7 2093319)) = family 8 66767238002621347
  rw [base_7_268402627,link_7_2093319_268402627,base_8_66767238002621347]
  decide +kernel
private theorem m1_18 : MapOK .c1 ⟨2093575,66767238002621347,[1,0,2,3,5,4,6,7]⟩ := by
  change Function.Bijective (permFn 7 [1,0,2,3,5,4,6,7]) ∧ relabel (permFn 7 [1,0,2,3,5,4,6,7]) (extend (family 7 268402627) (pairFamily 7 2093575)) = family 8 66767238002621347
  rw [base_7_268402627,link_7_2093575_268402627,base_8_66767238002621347]
  decide +kernel
private theorem m1_19 : MapOK .c1 ⟨2094087,66767238002621347,[1,0,2,3,5,6,4,7]⟩ := by
  change Function.Bijective (permFn 7 [1,0,2,3,5,6,4,7]) ∧ relabel (permFn 7 [1,0,2,3,5,6,4,7]) (extend (family 7 268402627) (pairFamily 7 2094087)) = family 8 66767238002621347
  rw [base_7_268402627,link_7_2094087_268402627,base_8_66767238002621347]
  decide +kernel
private theorem qs1 : ∀ q ∈ (stage .c1).model.clauses, CornerOK .c1 q :=
  (all_cons q1_0 (all_cons q1_1 (all_cons q1_2 (all_cons q1_3 (all_cons q1_4 (all_cons q1_5 (all_cons q1_6 (all_cons q1_7 (all_cons q1_8 (all_cons q1_9 (all_cons q1_10 (all_cons q1_11 (all_cons q1_12 (all_cons q1_13 (all_cons q1_14 (all_cons q1_15 (all_cons q1_16 (all_cons q1_17 (all_cons q1_18 (all_cons q1_19 (all_cons q1_20 (all_cons q1_21 (all_cons q1_22 all_nil)))))))))))))))))))))))
private theorem ms1 : ∀ r ∈ (stage .c1).maps, MapOK .c1 r :=
  (all_cons m1_0 (all_cons m1_1 (all_cons m1_2 (all_cons m1_3 (all_cons m1_4 (all_cons m1_5 (all_cons m1_6 (all_cons m1_7 (all_cons m1_8 (all_cons m1_9 (all_cons m1_10 (all_cons m1_11 (all_cons m1_12 (all_cons m1_13 (all_cons m1_14 (all_cons m1_15 (all_cons m1_16 (all_cons m1_17 (all_cons m1_18 (all_cons m1_19 all_nil))))))))))))))))))))
theorem result : Registered (stage .c1) := by
  refine ⟨shape7.1,shape7.2,?_,ms1⟩
  rw [← (LinkGeometry.checked .c1).2.2.1]
  exact qs1

#print axioms result
end FleetHelpers.RegisteredLinks.Check1
