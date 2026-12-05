import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegisteredLinks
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
private theorem shape7 : (pairRows 7).Nodup ∧ (pairRows 7).toFinset = (Finset.univ : Finset (Fin 7)).powersetCard 2 := by decide +kernel
private theorem shape8 : (pairRows 8).Nodup ∧ (pairRows 8).toFinset = (Finset.univ : Finset (Fin 8)).powersetCard 2 := by decide +kernel
private theorem shape9 : (pairRows 9).Nodup ∧ (pairRows 9).toFinset = (Finset.univ : Finset (Fin 9)).powersetCard 2 := by decide +kernel

private theorem q0_0 : CornerOK .c0 [0,1,5] := by decide +kernel
private theorem q0_1 : CornerOK .c0 [0,2,6] := by decide +kernel
private theorem q0_2 : CornerOK .c0 [1,3,10] := by decide +kernel
private theorem q0_3 : CornerOK .c0 [1,4,11] := by decide +kernel
private theorem q0_4 : CornerOK .c0 [2,3,12] := by decide +kernel
private theorem q0_5 : CornerOK .c0 [2,4,13] := by decide +kernel
private theorem q0_6 : CornerOK .c0 [3,4,14] := by decide +kernel
private theorem q0_7 : CornerOK .c0 [5,7,10] := by decide +kernel
private theorem q0_8 : CornerOK .c0 [5,8,11] := by decide +kernel
private theorem q0_9 : CornerOK .c0 [6,7,12] := by decide +kernel
private theorem q0_10 : CornerOK .c0 [6,8,13] := by decide +kernel
private theorem q0_11 : CornerOK .c0 [7,8,14] := by decide +kernel
private theorem q0_12 : CornerOK .c0 [9,10,12] := by decide +kernel
private theorem q0_13 : CornerOK .c0 [9,11,13] := by decide +kernel
private theorem m0_0 : MapOK .c0 ⟨1022,268402627,[0,1,2,3,4,5,6]⟩ := by decide +kernel
private theorem m0_1 : MapOK .c0 ⟨3997,1876655827,[0,1,2,3,4,5,6]⟩ := by decide +kernel
private theorem m0_2 : MapOK .c0 ⟨4057,1876655827,[1,0,2,3,4,5,6]⟩ := by decide +kernel
private theorem m0_3 : MapOK .c0 ⟨4060,1878752963,[0,1,2,3,4,5,6]⟩ := by decide +kernel
private theorem m0_4 : MapOK .c0 ⟨13211,1876655827,[0,1,3,2,4,5,6]⟩ := by decide +kernel
private theorem m0_5 : MapOK .c0 ⟨13241,1876655827,[1,0,3,2,4,5,6]⟩ := by decide +kernel
private theorem m0_6 : MapOK .c0 ⟨13242,1878752963,[0,1,3,2,4,5,6]⟩ := by decide +kernel
private theorem m0_7 : MapOK .c0 ⟨15481,1878752963,[3,2,4,5,0,1,6]⟩ := by decide +kernel
private theorem m0_8 : MapOK .c0 ⟨15751,1878752963,[2,3,4,5,0,1,6]⟩ := by decide +kernel
private theorem m0_9 : MapOK .c0 ⟨15769,268402627,[2,3,4,5,0,1,6]⟩ := by decide +kernel
private theorem m0_10 : MapOK .c0 ⟨18294,1876655827,[4,5,0,1,3,2,6]⟩ := by decide +kernel
private theorem m0_11 : MapOK .c0 ⟨19182,1876655827,[4,5,0,1,2,3,6]⟩ := by decide +kernel
private theorem m0_12 : MapOK .c0 ⟨21366,1876655827,[4,5,1,0,3,2,6]⟩ := by decide +kernel
private theorem m0_13 : MapOK .c0 ⟨21878,1878752963,[4,5,0,1,3,2,6]⟩ := by decide +kernel
private theorem m0_14 : MapOK .c0 ⟨23221,22798098131,[0,1,2,3,4,5,6]⟩ := by decide +kernel
private theorem m0_15 : MapOK .c0 ⟨23371,22798098131,[0,1,3,2,5,4,6]⟩ := by decide +kernel
private theorem m0_16 : MapOK .c0 ⟨25326,1876655827,[4,5,1,0,2,3,6]⟩ := by decide +kernel
private theorem m0_17 : MapOK .c0 ⟨26323,22798098131,[0,1,3,2,4,5,6]⟩ := by decide +kernel
private theorem m0_18 : MapOK .c0 ⟨26413,22798098131,[0,1,2,3,5,4,6]⟩ := by decide +kernel
private theorem m0_19 : MapOK .c0 ⟨26862,1878752963,[4,5,0,1,2,3,6]⟩ := by decide +kernel
private theorem m0_20 : MapOK .c0 ⟨31846,268402627,[4,5,0,1,2,3,6]⟩ := by decide +kernel
private theorem m0_21 : MapOK .c0 ⟨31849,1876655827,[3,2,4,5,0,1,6]⟩ := by decide +kernel
private theorem m0_22 : MapOK .c0 ⟨31857,1876655827,[3,2,4,5,1,0,6]⟩ := by decide +kernel
private theorem m0_23 : MapOK .c0 ⟨31879,1876655827,[2,3,4,5,0,1,6]⟩ := by decide +kernel
private theorem m0_24 : MapOK .c0 ⟨32007,1876655827,[2,3,4,5,1,0,6]⟩ := by decide +kernel
private theorem qs0 : ∀ q ∈ (stage .c0).model.clauses, CornerOK .c0 q :=
  (all_cons q0_0 (all_cons q0_1 (all_cons q0_2 (all_cons q0_3 (all_cons q0_4 (all_cons q0_5 (all_cons q0_6 (all_cons q0_7 (all_cons q0_8 (all_cons q0_9 (all_cons q0_10 (all_cons q0_11 (all_cons q0_12 (all_cons q0_13 all_nil))))))))))))))
private theorem ms0 : ∀ r ∈ (stage .c0).maps, MapOK .c0 r :=
  (all_cons m0_0 (all_cons m0_1 (all_cons m0_2 (all_cons m0_3 (all_cons m0_4 (all_cons m0_5 (all_cons m0_6 (all_cons m0_7 (all_cons m0_8 (all_cons m0_9 (all_cons m0_10 (all_cons m0_11 (all_cons m0_12 (all_cons m0_13 (all_cons m0_14 (all_cons m0_15 (all_cons m0_16 (all_cons m0_17 (all_cons m0_18 (all_cons m0_19 (all_cons m0_20 (all_cons m0_21 (all_cons m0_22 (all_cons m0_23 (all_cons m0_24 all_nil)))))))))))))))))))))))))
private theorem reg0 : Registered (stage .c0) := by
  refine ⟨shape6.1,shape6.2,?_,ms0⟩
  rw [← (LinkGeometry.checked .c0).2.2.1]
  exact qs0

private theorem q1_0 : CornerOK .c1 [0,1,6] := by decide +kernel
private theorem q1_1 : CornerOK .c1 [0,2,7] := by decide +kernel
private theorem q1_2 : CornerOK .c1 [1,3,12] := by decide +kernel
private theorem q1_3 : CornerOK .c1 [1,4,13] := by decide +kernel
private theorem q1_4 : CornerOK .c1 [1,5,14] := by decide +kernel
private theorem q1_5 : CornerOK .c1 [2,3,15] := by decide +kernel
private theorem q1_6 : CornerOK .c1 [2,4,16] := by decide +kernel
private theorem q1_7 : CornerOK .c1 [2,5,17] := by decide +kernel
private theorem q1_8 : CornerOK .c1 [3,4,18] := by decide +kernel
private theorem q1_9 : CornerOK .c1 [3,5,19] := by decide +kernel
private theorem q1_10 : CornerOK .c1 [4,5,20] := by decide +kernel
private theorem q1_11 : CornerOK .c1 [6,8,12] := by decide +kernel
private theorem q1_12 : CornerOK .c1 [6,9,13] := by decide +kernel
private theorem q1_13 : CornerOK .c1 [6,10,14] := by decide +kernel
private theorem q1_14 : CornerOK .c1 [7,8,15] := by decide +kernel
private theorem q1_15 : CornerOK .c1 [7,9,16] := by decide +kernel
private theorem q1_16 : CornerOK .c1 [7,10,17] := by decide +kernel
private theorem q1_17 : CornerOK .c1 [8,9,18] := by decide +kernel
private theorem q1_18 : CornerOK .c1 [8,10,19] := by decide +kernel
private theorem q1_19 : CornerOK .c1 [9,10,20] := by decide +kernel
private theorem q1_20 : CornerOK .c1 [11,12,15] := by decide +kernel
private theorem q1_21 : CornerOK .c1 [11,13,16] := by decide +kernel
private theorem q1_22 : CornerOK .c1 [11,14,17] := by decide +kernel
private theorem m1_0 : MapOK .c1 ⟨259897,3716898485156771,[0,1,2,3,4,5,6,7]⟩ := by decide +kernel
private theorem m1_1 : MapOK .c1 ⟨1044721,30738440985099171,[0,1,2,3,4,5,6,7]⟩ := by decide +kernel
private theorem m1_2 : MapOK .c1 ⟨1046023,30738440985099171,[1,0,2,3,4,5,6,7]⟩ := by decide +kernel
private theorem m1_3 : MapOK .c1 ⟨1046065,30738491954281379,[0,1,2,3,4,5,6,7]⟩ := by decide +kernel
private theorem m1_4 : MapOK .c1 ⟨1569001,30738440985099171,[0,1,2,3,5,4,6,7]⟩ := by decide +kernel
private theorem m1_5 : MapOK .c1 ⟨1570055,30738440985099171,[1,0,2,3,5,4,6,7]⟩ := by decide +kernel
private theorem m1_6 : MapOK .c1 ⟨1570089,30738491954281379,[0,1,2,3,5,4,6,7]⟩ := by decide +kernel
private theorem m1_7 : MapOK .c1 ⟨1831129,30738440985099171,[0,1,2,3,5,6,4,7]⟩ := by decide +kernel
private theorem m1_8 : MapOK .c1 ⟨1831687,30738440985099171,[1,0,2,3,5,6,4,7]⟩ := by decide +kernel
private theorem m1_9 : MapOK .c1 ⟨1831705,30738491954281379,[0,1,2,3,5,6,4,7]⟩ := by decide +kernel
private theorem m1_10 : MapOK .c1 ⟨1946854,30738491954281379,[5,6,0,1,2,3,7,4]⟩ := by decide +kernel
private theorem m1_11 : MapOK .c1 ⟨2020054,30738491954281379,[5,6,0,1,2,7,3,4]⟩ := by decide +kernel
private theorem m1_12 : MapOK .c1 ⟨2056654,30738491954281379,[5,6,0,1,7,2,3,4]⟩ := by decide +kernel
private theorem m1_13 : MapOK .c1 ⟨2093254,3716898485156771,[4,5,0,1,2,3,7,6]⟩ := by decide +kernel
private theorem m1_14 : MapOK .c1 ⟨2093257,66767238002621347,[0,1,2,3,4,5,6,7]⟩ := by decide +kernel
private theorem m1_15 : MapOK .c1 ⟨2093265,66767238002621347,[0,1,2,3,5,4,6,7]⟩ := by decide +kernel
private theorem m1_16 : MapOK .c1 ⟨2093281,66767238002621347,[0,1,2,3,5,6,4,7]⟩ := by decide +kernel
private theorem m1_17 : MapOK .c1 ⟨2093319,66767238002621347,[1,0,2,3,4,5,6,7]⟩ := by decide +kernel
private theorem m1_18 : MapOK .c1 ⟨2093575,66767238002621347,[1,0,2,3,5,4,6,7]⟩ := by decide +kernel
private theorem m1_19 : MapOK .c1 ⟨2094087,66767238002621347,[1,0,2,3,5,6,4,7]⟩ := by decide +kernel
private theorem qs1 : ∀ q ∈ (stage .c1).model.clauses, CornerOK .c1 q :=
  (all_cons q1_0 (all_cons q1_1 (all_cons q1_2 (all_cons q1_3 (all_cons q1_4 (all_cons q1_5 (all_cons q1_6 (all_cons q1_7 (all_cons q1_8 (all_cons q1_9 (all_cons q1_10 (all_cons q1_11 (all_cons q1_12 (all_cons q1_13 (all_cons q1_14 (all_cons q1_15 (all_cons q1_16 (all_cons q1_17 (all_cons q1_18 (all_cons q1_19 (all_cons q1_20 (all_cons q1_21 (all_cons q1_22 all_nil)))))))))))))))))))))))
private theorem ms1 : ∀ r ∈ (stage .c1).maps, MapOK .c1 r :=
  (all_cons m1_0 (all_cons m1_1 (all_cons m1_2 (all_cons m1_3 (all_cons m1_4 (all_cons m1_5 (all_cons m1_6 (all_cons m1_7 (all_cons m1_8 (all_cons m1_9 (all_cons m1_10 (all_cons m1_11 (all_cons m1_12 (all_cons m1_13 (all_cons m1_14 (all_cons m1_15 (all_cons m1_16 (all_cons m1_17 (all_cons m1_18 (all_cons m1_19 all_nil))))))))))))))))))))
private theorem reg1 : Registered (stage .c1) := by
  refine ⟨shape7.1,shape7.2,?_,ms1⟩
  rw [← (LinkGeometry.checked .c1).2.2.1]
  exact qs1

private theorem q2_0 : CornerOK .c2 [0,1,6] := by decide +kernel
private theorem q2_1 : CornerOK .c2 [0,2,7] := by decide +kernel
private theorem q2_2 : CornerOK .c2 [0,5,10] := by decide +kernel
private theorem q2_3 : CornerOK .c2 [1,3,12] := by decide +kernel
private theorem q2_4 : CornerOK .c2 [1,4,13] := by decide +kernel
private theorem q2_5 : CornerOK .c2 [2,3,15] := by decide +kernel
private theorem q2_6 : CornerOK .c2 [2,4,16] := by decide +kernel
private theorem q2_7 : CornerOK .c2 [2,5,17] := by decide +kernel
private theorem q2_8 : CornerOK .c2 [3,4,18] := by decide +kernel
private theorem q2_9 : CornerOK .c2 [3,5,19] := by decide +kernel
private theorem q2_10 : CornerOK .c2 [4,5,20] := by decide +kernel
private theorem q2_11 : CornerOK .c2 [6,8,12] := by decide +kernel
private theorem q2_12 : CornerOK .c2 [6,9,13] := by decide +kernel
private theorem q2_13 : CornerOK .c2 [7,8,15] := by decide +kernel
private theorem q2_14 : CornerOK .c2 [7,9,16] := by decide +kernel
private theorem q2_15 : CornerOK .c2 [8,9,18] := by decide +kernel
private theorem q2_16 : CornerOK .c2 [8,10,19] := by decide +kernel
private theorem q2_17 : CornerOK .c2 [9,10,20] := by decide +kernel
private theorem q2_18 : CornerOK .c2 [11,12,15] := by decide +kernel
private theorem q2_19 : CornerOK .c2 [11,13,16] := by decide +kernel
private theorem q2_20 : CornerOK .c2 [11,14,17] := by decide +kernel
private theorem q2_21 : CornerOK .c2 [12,14,19] := by decide +kernel
private theorem q2_22 : CornerOK .c2 [13,14,20] := by decide +kernel
private theorem m2_0 : MapOK .c2 ⟨839414,27350347158519187,[0,1,2,3,4,5,6,7]⟩ := by decide +kernel
private theorem m2_1 : MapOK .c2 ⟨1396206,27350347158519187,[0,1,2,3,5,4,6,7]⟩ := by decide +kernel
private theorem m2_2 : MapOK .c2 ⟨1815769,57735883567118771,[0,1,2,3,4,5,6,7]⟩ := by decide +kernel
private theorem m2_3 : MapOK .c2 ⟨1946854,66767238002621347,[4,5,1,0,2,3,7,6]⟩ := by decide +kernel
private theorem m2_4 : MapOK .c2 ⟨1952998,57735883567118771,[0,7,1,4,3,6,5,2]⟩ := by decide +kernel
private theorem m2_5 : MapOK .c2 ⟨2077894,30738440985099171,[5,4,1,0,2,3,7,6]⟩ := by decide +kernel
private theorem m2_6 : MapOK .c2 ⟨2077897,27350347158519187,[3,2,5,4,0,1,7,6]⟩ := by decide +kernel
private theorem m2_7 : MapOK .c2 ⟨2077905,27350347158519187,[3,2,5,4,1,0,7,6]⟩ := by decide +kernel
private theorem m2_8 : MapOK .c2 ⟨2077922,30738440985099171,[5,4,1,7,2,3,0,6]⟩ := by decide +kernel
private theorem qs2 : ∀ q ∈ (stage .c2).model.clauses, CornerOK .c2 q :=
  (all_cons q2_0 (all_cons q2_1 (all_cons q2_2 (all_cons q2_3 (all_cons q2_4 (all_cons q2_5 (all_cons q2_6 (all_cons q2_7 (all_cons q2_8 (all_cons q2_9 (all_cons q2_10 (all_cons q2_11 (all_cons q2_12 (all_cons q2_13 (all_cons q2_14 (all_cons q2_15 (all_cons q2_16 (all_cons q2_17 (all_cons q2_18 (all_cons q2_19 (all_cons q2_20 (all_cons q2_21 (all_cons q2_22 all_nil)))))))))))))))))))))))
private theorem ms2 : ∀ r ∈ (stage .c2).maps, MapOK .c2 r :=
  (all_cons m2_0 (all_cons m2_1 (all_cons m2_2 (all_cons m2_3 (all_cons m2_4 (all_cons m2_5 (all_cons m2_6 (all_cons m2_7 (all_cons m2_8 all_nil)))))))))
private theorem reg2 : Registered (stage .c2) := by
  refine ⟨shape7.1,shape7.2,?_,ms2⟩
  rw [← (LinkGeometry.checked .c2).2.2.1]
  exact qs2

private theorem q3_0 : CornerOK .c3 [0,1,6] := by decide +kernel
private theorem q3_1 : CornerOK .c3 [0,2,7] := by decide +kernel
private theorem q3_2 : CornerOK .c3 [1,3,12] := by decide +kernel
private theorem q3_3 : CornerOK .c3 [1,4,13] := by decide +kernel
private theorem q3_4 : CornerOK .c3 [2,3,15] := by decide +kernel
private theorem q3_5 : CornerOK .c3 [2,4,16] := by decide +kernel
private theorem q3_6 : CornerOK .c3 [2,5,17] := by decide +kernel
private theorem q3_7 : CornerOK .c3 [3,4,18] := by decide +kernel
private theorem q3_8 : CornerOK .c3 [3,5,19] := by decide +kernel
private theorem q3_9 : CornerOK .c3 [4,5,20] := by decide +kernel
private theorem q3_10 : CornerOK .c3 [6,8,12] := by decide +kernel
private theorem q3_11 : CornerOK .c3 [6,9,13] := by decide +kernel
private theorem q3_12 : CornerOK .c3 [7,8,15] := by decide +kernel
private theorem q3_13 : CornerOK .c3 [7,9,16] := by decide +kernel
private theorem q3_14 : CornerOK .c3 [7,10,17] := by decide +kernel
private theorem q3_15 : CornerOK .c3 [8,9,18] := by decide +kernel
private theorem q3_16 : CornerOK .c3 [8,10,19] := by decide +kernel
private theorem q3_17 : CornerOK .c3 [9,10,20] := by decide +kernel
private theorem q3_18 : CornerOK .c3 [11,12,15] := by decide +kernel
private theorem q3_19 : CornerOK .c3 [11,13,16] := by decide +kernel
private theorem q3_20 : CornerOK .c3 [11,14,17] := by decide +kernel
private theorem q3_21 : CornerOK .c3 [12,14,19] := by decide +kernel
private theorem q3_22 : CornerOK .c3 [13,14,20] := by decide +kernel
private theorem m3_0 : MapOK .c3 ⟨259897,30738491954281379,[0,1,7,2,5,6,4,3]⟩ := by decide +kernel
private theorem m3_1 : MapOK .c3 ⟨839414,57735883567118771,[4,5,1,0,3,2,7,6]⟩ := by decide +kernel
private theorem m3_2 : MapOK .c3 ⟨1396206,57735883567118771,[4,5,1,0,2,3,7,6]⟩ := by decide +kernel
private theorem m3_3 : MapOK .c3 ⟨1946854,30738440985099171,[5,6,1,0,2,3,7,4]⟩ := by decide +kernel
private theorem m3_4 : MapOK .c3 ⟨1952998,27350347158519187,[3,6,2,0,4,7,1,5]⟩ := by decide +kernel
private theorem qs3 : ∀ q ∈ (stage .c3).model.clauses, CornerOK .c3 q :=
  (all_cons q3_0 (all_cons q3_1 (all_cons q3_2 (all_cons q3_3 (all_cons q3_4 (all_cons q3_5 (all_cons q3_6 (all_cons q3_7 (all_cons q3_8 (all_cons q3_9 (all_cons q3_10 (all_cons q3_11 (all_cons q3_12 (all_cons q3_13 (all_cons q3_14 (all_cons q3_15 (all_cons q3_16 (all_cons q3_17 (all_cons q3_18 (all_cons q3_19 (all_cons q3_20 (all_cons q3_21 (all_cons q3_22 all_nil)))))))))))))))))))))))
private theorem ms3 : ∀ r ∈ (stage .c3).maps, MapOK .c3 r :=
  (all_cons m3_0 (all_cons m3_1 (all_cons m3_2 (all_cons m3_3 (all_cons m3_4 all_nil)))))
private theorem reg3 : Registered (stage .c3) := by
  refine ⟨shape7.1,shape7.2,?_,ms3⟩
  rw [← (LinkGeometry.checked .c3).2.2.1]
  exact qs3

private theorem q4_0 : CornerOK .c4 [0,1,6] := by decide +kernel
private theorem q4_1 : CornerOK .c4 [0,2,7] := by decide +kernel
private theorem q4_2 : CornerOK .c4 [0,5,10] := by decide +kernel
private theorem q4_3 : CornerOK .c4 [1,3,12] := by decide +kernel
private theorem q4_4 : CornerOK .c4 [1,4,13] := by decide +kernel
private theorem q4_5 : CornerOK .c4 [2,3,15] := by decide +kernel
private theorem q4_6 : CornerOK .c4 [2,4,16] := by decide +kernel
private theorem q4_7 : CornerOK .c4 [2,5,17] := by decide +kernel
private theorem q4_8 : CornerOK .c4 [3,4,18] := by decide +kernel
private theorem q4_9 : CornerOK .c4 [4,5,20] := by decide +kernel
private theorem q4_10 : CornerOK .c4 [6,8,12] := by decide +kernel
private theorem q4_11 : CornerOK .c4 [6,9,13] := by decide +kernel
private theorem q4_12 : CornerOK .c4 [6,10,14] := by decide +kernel
private theorem q4_13 : CornerOK .c4 [7,8,15] := by decide +kernel
private theorem q4_14 : CornerOK .c4 [7,9,16] := by decide +kernel
private theorem q4_15 : CornerOK .c4 [8,9,18] := by decide +kernel
private theorem q4_16 : CornerOK .c4 [8,10,19] := by decide +kernel
private theorem q4_17 : CornerOK .c4 [11,12,15] := by decide +kernel
private theorem q4_18 : CornerOK .c4 [11,13,16] := by decide +kernel
private theorem q4_19 : CornerOK .c4 [11,14,17] := by decide +kernel
private theorem q4_20 : CornerOK .c4 [13,14,20] := by decide +kernel
private theorem q4_21 : CornerOK .c4 [15,17,19] := by decide +kernel
private theorem q4_22 : CornerOK .c4 [18,19,20] := by decide +kernel
private theorem qs4 : ∀ q ∈ (stage .c4).model.clauses, CornerOK .c4 q :=
  (all_cons q4_0 (all_cons q4_1 (all_cons q4_2 (all_cons q4_3 (all_cons q4_4 (all_cons q4_5 (all_cons q4_6 (all_cons q4_7 (all_cons q4_8 (all_cons q4_9 (all_cons q4_10 (all_cons q4_11 (all_cons q4_12 (all_cons q4_13 (all_cons q4_14 (all_cons q4_15 (all_cons q4_16 (all_cons q4_17 (all_cons q4_18 (all_cons q4_19 (all_cons q4_20 (all_cons q4_21 (all_cons q4_22 all_nil)))))))))))))))))))))))
private theorem ms4 : ∀ r ∈ (stage .c4).maps, MapOK .c4 r :=
  all_nil
private theorem reg4 : Registered (stage .c4) := by
  refine ⟨shape7.1,shape7.2,?_,ms4⟩
  rw [← (LinkGeometry.checked .c4).2.2.1]
  exact qs4

private theorem q5_0 : CornerOK .c5 [0,1,7] := by decide +kernel
private theorem q5_1 : CornerOK .c5 [0,2,8] := by decide +kernel
private theorem q5_2 : CornerOK .c5 [0,6,12] := by decide +kernel
private theorem q5_3 : CornerOK .c5 [1,3,14] := by decide +kernel
private theorem q5_4 : CornerOK .c5 [1,4,15] := by decide +kernel
private theorem q5_5 : CornerOK .c5 [1,5,16] := by decide +kernel
private theorem q5_6 : CornerOK .c5 [2,3,18] := by decide +kernel
private theorem q5_7 : CornerOK .c5 [2,4,19] := by decide +kernel
private theorem q5_8 : CornerOK .c5 [2,5,20] := by decide +kernel
private theorem q5_9 : CornerOK .c5 [3,4,22] := by decide +kernel
private theorem q5_10 : CornerOK .c5 [3,5,23] := by decide +kernel
private theorem q5_11 : CornerOK .c5 [3,6,24] := by decide +kernel
private theorem q5_12 : CornerOK .c5 [4,5,25] := by decide +kernel
private theorem q5_13 : CornerOK .c5 [4,6,26] := by decide +kernel
private theorem q5_14 : CornerOK .c5 [5,6,27] := by decide +kernel
private theorem q5_15 : CornerOK .c5 [7,9,14] := by decide +kernel
private theorem q5_16 : CornerOK .c5 [7,10,15] := by decide +kernel
private theorem q5_17 : CornerOK .c5 [7,11,16] := by decide +kernel
private theorem q5_18 : CornerOK .c5 [8,9,18] := by decide +kernel
private theorem q5_19 : CornerOK .c5 [8,10,19] := by decide +kernel
private theorem q5_20 : CornerOK .c5 [8,11,20] := by decide +kernel
private theorem q5_21 : CornerOK .c5 [9,10,22] := by decide +kernel
private theorem q5_22 : CornerOK .c5 [9,11,23] := by decide +kernel
private theorem q5_23 : CornerOK .c5 [9,12,24] := by decide +kernel
private theorem q5_24 : CornerOK .c5 [10,11,25] := by decide +kernel
private theorem q5_25 : CornerOK .c5 [10,12,26] := by decide +kernel
private theorem q5_26 : CornerOK .c5 [11,12,27] := by decide +kernel
private theorem q5_27 : CornerOK .c5 [13,14,18] := by decide +kernel
private theorem q5_28 : CornerOK .c5 [13,15,19] := by decide +kernel
private theorem q5_29 : CornerOK .c5 [13,16,20] := by decide +kernel
private theorem q5_30 : CornerOK .c5 [14,17,24] := by decide +kernel
private theorem q5_31 : CornerOK .c5 [15,17,26] := by decide +kernel
private theorem q5_32 : CornerOK .c5 [16,17,27] := by decide +kernel
private theorem q5_33 : CornerOK .c5 [18,21,24] := by decide +kernel
private theorem q5_34 : CornerOK .c5 [19,21,26] := by decide +kernel
private theorem q5_35 : CornerOK .c5 [20,21,27] := by decide +kernel
private theorem m5_0 : MapOK .c5 ⟨266195398,17916298368533164046874403,[0,1,2,3,4,5,6,7,8]⟩ := by decide +kernel
private theorem qs5 : ∀ q ∈ (stage .c5).model.clauses, CornerOK .c5 q :=
  (all_cons q5_0 (all_cons q5_1 (all_cons q5_2 (all_cons q5_3 (all_cons q5_4 (all_cons q5_5 (all_cons q5_6 (all_cons q5_7 (all_cons q5_8 (all_cons q5_9 (all_cons q5_10 (all_cons q5_11 (all_cons q5_12 (all_cons q5_13 (all_cons q5_14 (all_cons q5_15 (all_cons q5_16 (all_cons q5_17 (all_cons q5_18 (all_cons q5_19 (all_cons q5_20 (all_cons q5_21 (all_cons q5_22 (all_cons q5_23 (all_cons q5_24 (all_cons q5_25 (all_cons q5_26 (all_cons q5_27 (all_cons q5_28 (all_cons q5_29 (all_cons q5_30 (all_cons q5_31 (all_cons q5_32 (all_cons q5_33 (all_cons q5_34 (all_cons q5_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms5 : ∀ r ∈ (stage .c5).maps, MapOK .c5 r :=
  (all_cons m5_0 all_nil)
private theorem reg5 : Registered (stage .c5) := by
  refine ⟨shape8.1,shape8.2,?_,ms5⟩
  rw [← (LinkGeometry.checked .c5).2.2.1]
  exact qs5

private theorem q6_0 : CornerOK .c6 [0,1,7] := by decide +kernel
private theorem q6_1 : CornerOK .c6 [0,2,8] := by decide +kernel
private theorem q6_2 : CornerOK .c6 [0,6,12] := by decide +kernel
private theorem q6_3 : CornerOK .c6 [1,3,14] := by decide +kernel
private theorem q6_4 : CornerOK .c6 [1,4,15] := by decide +kernel
private theorem q6_5 : CornerOK .c6 [1,5,16] := by decide +kernel
private theorem q6_6 : CornerOK .c6 [2,3,18] := by decide +kernel
private theorem q6_7 : CornerOK .c6 [2,4,19] := by decide +kernel
private theorem q6_8 : CornerOK .c6 [2,5,20] := by decide +kernel
private theorem q6_9 : CornerOK .c6 [3,4,22] := by decide +kernel
private theorem q6_10 : CornerOK .c6 [3,5,23] := by decide +kernel
private theorem q6_11 : CornerOK .c6 [4,5,25] := by decide +kernel
private theorem q6_12 : CornerOK .c6 [4,6,26] := by decide +kernel
private theorem q6_13 : CornerOK .c6 [5,6,27] := by decide +kernel
private theorem q6_14 : CornerOK .c6 [7,9,14] := by decide +kernel
private theorem q6_15 : CornerOK .c6 [7,10,15] := by decide +kernel
private theorem q6_16 : CornerOK .c6 [7,11,16] := by decide +kernel
private theorem q6_17 : CornerOK .c6 [7,12,17] := by decide +kernel
private theorem q6_18 : CornerOK .c6 [8,9,18] := by decide +kernel
private theorem q6_19 : CornerOK .c6 [8,10,19] := by decide +kernel
private theorem q6_20 : CornerOK .c6 [8,11,20] := by decide +kernel
private theorem q6_21 : CornerOK .c6 [8,12,21] := by decide +kernel
private theorem q6_22 : CornerOK .c6 [9,10,22] := by decide +kernel
private theorem q6_23 : CornerOK .c6 [9,11,23] := by decide +kernel
private theorem q6_24 : CornerOK .c6 [10,11,25] := by decide +kernel
private theorem q6_25 : CornerOK .c6 [13,14,18] := by decide +kernel
private theorem q6_26 : CornerOK .c6 [13,15,19] := by decide +kernel
private theorem q6_27 : CornerOK .c6 [13,16,20] := by decide +kernel
private theorem q6_28 : CornerOK .c6 [14,17,24] := by decide +kernel
private theorem q6_29 : CornerOK .c6 [15,17,26] := by decide +kernel
private theorem q6_30 : CornerOK .c6 [16,17,27] := by decide +kernel
private theorem q6_31 : CornerOK .c6 [18,21,24] := by decide +kernel
private theorem q6_32 : CornerOK .c6 [19,21,26] := by decide +kernel
private theorem q6_33 : CornerOK .c6 [20,21,27] := by decide +kernel
private theorem q6_34 : CornerOK .c6 [22,24,26] := by decide +kernel
private theorem q6_35 : CornerOK .c6 [23,24,27] := by decide +kernel
private theorem qs6 : ∀ q ∈ (stage .c6).model.clauses, CornerOK .c6 q :=
  (all_cons q6_0 (all_cons q6_1 (all_cons q6_2 (all_cons q6_3 (all_cons q6_4 (all_cons q6_5 (all_cons q6_6 (all_cons q6_7 (all_cons q6_8 (all_cons q6_9 (all_cons q6_10 (all_cons q6_11 (all_cons q6_12 (all_cons q6_13 (all_cons q6_14 (all_cons q6_15 (all_cons q6_16 (all_cons q6_17 (all_cons q6_18 (all_cons q6_19 (all_cons q6_20 (all_cons q6_21 (all_cons q6_22 (all_cons q6_23 (all_cons q6_24 (all_cons q6_25 (all_cons q6_26 (all_cons q6_27 (all_cons q6_28 (all_cons q6_29 (all_cons q6_30 (all_cons q6_31 (all_cons q6_32 (all_cons q6_33 (all_cons q6_34 (all_cons q6_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms6 : ∀ r ∈ (stage .c6).maps, MapOK .c6 r :=
  all_nil
private theorem reg6 : Registered (stage .c6) := by
  refine ⟨shape8.1,shape8.2,?_,ms6⟩
  rw [← (LinkGeometry.checked .c6).2.2.1]
  exact qs6

private theorem q7_0 : CornerOK .c7 [0,1,7] := by decide +kernel
private theorem q7_1 : CornerOK .c7 [0,2,8] := by decide +kernel
private theorem q7_2 : CornerOK .c7 [0,6,12] := by decide +kernel
private theorem q7_3 : CornerOK .c7 [1,3,14] := by decide +kernel
private theorem q7_4 : CornerOK .c7 [1,4,15] := by decide +kernel
private theorem q7_5 : CornerOK .c7 [1,5,16] := by decide +kernel
private theorem q7_6 : CornerOK .c7 [2,3,18] := by decide +kernel
private theorem q7_7 : CornerOK .c7 [2,4,19] := by decide +kernel
private theorem q7_8 : CornerOK .c7 [2,5,20] := by decide +kernel
private theorem q7_9 : CornerOK .c7 [3,4,22] := by decide +kernel
private theorem q7_10 : CornerOK .c7 [3,5,23] := by decide +kernel
private theorem q7_11 : CornerOK .c7 [4,5,25] := by decide +kernel
private theorem q7_12 : CornerOK .c7 [4,6,26] := by decide +kernel
private theorem q7_13 : CornerOK .c7 [5,6,27] := by decide +kernel
private theorem q7_14 : CornerOK .c7 [7,9,14] := by decide +kernel
private theorem q7_15 : CornerOK .c7 [7,10,15] := by decide +kernel
private theorem q7_16 : CornerOK .c7 [7,11,16] := by decide +kernel
private theorem q7_17 : CornerOK .c7 [8,9,18] := by decide +kernel
private theorem q7_18 : CornerOK .c7 [8,10,19] := by decide +kernel
private theorem q7_19 : CornerOK .c7 [8,11,20] := by decide +kernel
private theorem q7_20 : CornerOK .c7 [9,10,22] := by decide +kernel
private theorem q7_21 : CornerOK .c7 [9,11,23] := by decide +kernel
private theorem q7_22 : CornerOK .c7 [10,11,25] := by decide +kernel
private theorem q7_23 : CornerOK .c7 [10,12,26] := by decide +kernel
private theorem q7_24 : CornerOK .c7 [11,12,27] := by decide +kernel
private theorem q7_25 : CornerOK .c7 [13,14,18] := by decide +kernel
private theorem q7_26 : CornerOK .c7 [13,15,19] := by decide +kernel
private theorem q7_27 : CornerOK .c7 [13,16,20] := by decide +kernel
private theorem q7_28 : CornerOK .c7 [14,17,24] := by decide +kernel
private theorem q7_29 : CornerOK .c7 [15,17,26] := by decide +kernel
private theorem q7_30 : CornerOK .c7 [16,17,27] := by decide +kernel
private theorem q7_31 : CornerOK .c7 [18,21,24] := by decide +kernel
private theorem q7_32 : CornerOK .c7 [19,21,26] := by decide +kernel
private theorem q7_33 : CornerOK .c7 [20,21,27] := by decide +kernel
private theorem q7_34 : CornerOK .c7 [22,24,26] := by decide +kernel
private theorem q7_35 : CornerOK .c7 [23,24,27] := by decide +kernel
private theorem m7_0 : MapOK .c7 ⟨66819022,3607389430744597176186659,[0,1,2,3,4,5,6,7,8]⟩ := by decide +kernel
private theorem qs7 : ∀ q ∈ (stage .c7).model.clauses, CornerOK .c7 q :=
  (all_cons q7_0 (all_cons q7_1 (all_cons q7_2 (all_cons q7_3 (all_cons q7_4 (all_cons q7_5 (all_cons q7_6 (all_cons q7_7 (all_cons q7_8 (all_cons q7_9 (all_cons q7_10 (all_cons q7_11 (all_cons q7_12 (all_cons q7_13 (all_cons q7_14 (all_cons q7_15 (all_cons q7_16 (all_cons q7_17 (all_cons q7_18 (all_cons q7_19 (all_cons q7_20 (all_cons q7_21 (all_cons q7_22 (all_cons q7_23 (all_cons q7_24 (all_cons q7_25 (all_cons q7_26 (all_cons q7_27 (all_cons q7_28 (all_cons q7_29 (all_cons q7_30 (all_cons q7_31 (all_cons q7_32 (all_cons q7_33 (all_cons q7_34 (all_cons q7_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms7 : ∀ r ∈ (stage .c7).maps, MapOK .c7 r :=
  (all_cons m7_0 all_nil)
private theorem reg7 : Registered (stage .c7) := by
  refine ⟨shape8.1,shape8.2,?_,ms7⟩
  rw [← (LinkGeometry.checked .c7).2.2.1]
  exact qs7

private theorem q8_0 : CornerOK .c8 [0,1,7] := by decide +kernel
private theorem q8_1 : CornerOK .c8 [0,2,8] := by decide +kernel
private theorem q8_2 : CornerOK .c8 [0,6,12] := by decide +kernel
private theorem q8_3 : CornerOK .c8 [1,3,14] := by decide +kernel
private theorem q8_4 : CornerOK .c8 [1,4,15] := by decide +kernel
private theorem q8_5 : CornerOK .c8 [1,5,16] := by decide +kernel
private theorem q8_6 : CornerOK .c8 [2,3,18] := by decide +kernel
private theorem q8_7 : CornerOK .c8 [2,4,19] := by decide +kernel
private theorem q8_8 : CornerOK .c8 [2,5,20] := by decide +kernel
private theorem q8_9 : CornerOK .c8 [3,4,22] := by decide +kernel
private theorem q8_10 : CornerOK .c8 [3,5,23] := by decide +kernel
private theorem q8_11 : CornerOK .c8 [3,6,24] := by decide +kernel
private theorem q8_12 : CornerOK .c8 [4,5,25] := by decide +kernel
private theorem q8_13 : CornerOK .c8 [7,9,14] := by decide +kernel
private theorem q8_14 : CornerOK .c8 [7,10,15] := by decide +kernel
private theorem q8_15 : CornerOK .c8 [7,11,16] := by decide +kernel
private theorem q8_16 : CornerOK .c8 [7,12,17] := by decide +kernel
private theorem q8_17 : CornerOK .c8 [8,9,18] := by decide +kernel
private theorem q8_18 : CornerOK .c8 [8,10,19] := by decide +kernel
private theorem q8_19 : CornerOK .c8 [8,11,20] := by decide +kernel
private theorem q8_20 : CornerOK .c8 [8,12,21] := by decide +kernel
private theorem q8_21 : CornerOK .c8 [9,10,22] := by decide +kernel
private theorem q8_22 : CornerOK .c8 [9,11,23] := by decide +kernel
private theorem q8_23 : CornerOK .c8 [10,11,25] := by decide +kernel
private theorem q8_24 : CornerOK .c8 [13,14,18] := by decide +kernel
private theorem q8_25 : CornerOK .c8 [13,15,19] := by decide +kernel
private theorem q8_26 : CornerOK .c8 [13,16,20] := by decide +kernel
private theorem q8_27 : CornerOK .c8 [14,17,24] := by decide +kernel
private theorem q8_28 : CornerOK .c8 [15,17,26] := by decide +kernel
private theorem q8_29 : CornerOK .c8 [16,17,27] := by decide +kernel
private theorem q8_30 : CornerOK .c8 [18,21,24] := by decide +kernel
private theorem q8_31 : CornerOK .c8 [19,21,26] := by decide +kernel
private theorem q8_32 : CornerOK .c8 [20,21,27] := by decide +kernel
private theorem q8_33 : CornerOK .c8 [22,24,26] := by decide +kernel
private theorem q8_34 : CornerOK .c8 [23,24,27] := by decide +kernel
private theorem q8_35 : CornerOK .c8 [25,26,27] := by decide +kernel
private theorem qs8 : ∀ q ∈ (stage .c8).model.clauses, CornerOK .c8 q :=
  (all_cons q8_0 (all_cons q8_1 (all_cons q8_2 (all_cons q8_3 (all_cons q8_4 (all_cons q8_5 (all_cons q8_6 (all_cons q8_7 (all_cons q8_8 (all_cons q8_9 (all_cons q8_10 (all_cons q8_11 (all_cons q8_12 (all_cons q8_13 (all_cons q8_14 (all_cons q8_15 (all_cons q8_16 (all_cons q8_17 (all_cons q8_18 (all_cons q8_19 (all_cons q8_20 (all_cons q8_21 (all_cons q8_22 (all_cons q8_23 (all_cons q8_24 (all_cons q8_25 (all_cons q8_26 (all_cons q8_27 (all_cons q8_28 (all_cons q8_29 (all_cons q8_30 (all_cons q8_31 (all_cons q8_32 (all_cons q8_33 (all_cons q8_34 (all_cons q8_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms8 : ∀ r ∈ (stage .c8).maps, MapOK .c8 r :=
  all_nil
private theorem reg8 : Registered (stage .c8) := by
  refine ⟨shape8.1,shape8.2,?_,ms8⟩
  rw [← (LinkGeometry.checked .c8).2.2.1]
  exact qs8

private theorem q9_0 : CornerOK .c9 [0,1,7] := by decide +kernel
private theorem q9_1 : CornerOK .c9 [0,2,8] := by decide +kernel
private theorem q9_2 : CornerOK .c9 [0,5,11] := by decide +kernel
private theorem q9_3 : CornerOK .c9 [1,3,14] := by decide +kernel
private theorem q9_4 : CornerOK .c9 [1,4,15] := by decide +kernel
private theorem q9_5 : CornerOK .c9 [1,6,17] := by decide +kernel
private theorem q9_6 : CornerOK .c9 [2,3,18] := by decide +kernel
private theorem q9_7 : CornerOK .c9 [2,4,19] := by decide +kernel
private theorem q9_8 : CornerOK .c9 [2,5,20] := by decide +kernel
private theorem q9_9 : CornerOK .c9 [2,6,21] := by decide +kernel
private theorem q9_10 : CornerOK .c9 [3,4,22] := by decide +kernel
private theorem q9_11 : CornerOK .c9 [3,5,23] := by decide +kernel
private theorem q9_12 : CornerOK .c9 [4,5,25] := by decide +kernel
private theorem q9_13 : CornerOK .c9 [4,6,26] := by decide +kernel
private theorem q9_14 : CornerOK .c9 [5,6,27] := by decide +kernel
private theorem q9_15 : CornerOK .c9 [7,9,14] := by decide +kernel
private theorem q9_16 : CornerOK .c9 [7,10,15] := by decide +kernel
private theorem q9_17 : CornerOK .c9 [7,12,17] := by decide +kernel
private theorem q9_18 : CornerOK .c9 [8,9,18] := by decide +kernel
private theorem q9_19 : CornerOK .c9 [8,10,19] := by decide +kernel
private theorem q9_20 : CornerOK .c9 [8,12,21] := by decide +kernel
private theorem q9_21 : CornerOK .c9 [9,10,22] := by decide +kernel
private theorem q9_22 : CornerOK .c9 [9,11,23] := by decide +kernel
private theorem q9_23 : CornerOK .c9 [10,11,25] := by decide +kernel
private theorem q9_24 : CornerOK .c9 [10,12,26] := by decide +kernel
private theorem q9_25 : CornerOK .c9 [11,12,27] := by decide +kernel
private theorem q9_26 : CornerOK .c9 [13,14,18] := by decide +kernel
private theorem q9_27 : CornerOK .c9 [13,15,19] := by decide +kernel
private theorem q9_28 : CornerOK .c9 [13,16,20] := by decide +kernel
private theorem q9_29 : CornerOK .c9 [13,17,21] := by decide +kernel
private theorem q9_30 : CornerOK .c9 [14,16,23] := by decide +kernel
private theorem q9_31 : CornerOK .c9 [15,16,25] := by decide +kernel
private theorem q9_32 : CornerOK .c9 [16,17,27] := by decide +kernel
private theorem q9_33 : CornerOK .c9 [18,21,24] := by decide +kernel
private theorem q9_34 : CornerOK .c9 [22,24,26] := by decide +kernel
private theorem q9_35 : CornerOK .c9 [23,24,27] := by decide +kernel
private theorem m9_0 : MapOK .c9 ⟨251578825,3607389430744597176186659,[2,4,7,0,5,8,1,6,3]⟩ := by decide +kernel
private theorem qs9 : ∀ q ∈ (stage .c9).model.clauses, CornerOK .c9 q :=
  (all_cons q9_0 (all_cons q9_1 (all_cons q9_2 (all_cons q9_3 (all_cons q9_4 (all_cons q9_5 (all_cons q9_6 (all_cons q9_7 (all_cons q9_8 (all_cons q9_9 (all_cons q9_10 (all_cons q9_11 (all_cons q9_12 (all_cons q9_13 (all_cons q9_14 (all_cons q9_15 (all_cons q9_16 (all_cons q9_17 (all_cons q9_18 (all_cons q9_19 (all_cons q9_20 (all_cons q9_21 (all_cons q9_22 (all_cons q9_23 (all_cons q9_24 (all_cons q9_25 (all_cons q9_26 (all_cons q9_27 (all_cons q9_28 (all_cons q9_29 (all_cons q9_30 (all_cons q9_31 (all_cons q9_32 (all_cons q9_33 (all_cons q9_34 (all_cons q9_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms9 : ∀ r ∈ (stage .c9).maps, MapOK .c9 r :=
  (all_cons m9_0 all_nil)
private theorem reg9 : Registered (stage .c9) := by
  refine ⟨shape8.1,shape8.2,?_,ms9⟩
  rw [← (LinkGeometry.checked .c9).2.2.1]
  exact qs9

private theorem q10_0 : CornerOK .c10 [0,1,7] := by decide +kernel
private theorem q10_1 : CornerOK .c10 [0,2,8] := by decide +kernel
private theorem q10_2 : CornerOK .c10 [0,5,11] := by decide +kernel
private theorem q10_3 : CornerOK .c10 [0,6,12] := by decide +kernel
private theorem q10_4 : CornerOK .c10 [1,3,14] := by decide +kernel
private theorem q10_5 : CornerOK .c10 [1,4,15] := by decide +kernel
private theorem q10_6 : CornerOK .c10 [2,3,18] := by decide +kernel
private theorem q10_7 : CornerOK .c10 [2,4,19] := by decide +kernel
private theorem q10_8 : CornerOK .c10 [2,5,20] := by decide +kernel
private theorem q10_9 : CornerOK .c10 [3,4,22] := by decide +kernel
private theorem q10_10 : CornerOK .c10 [3,5,23] := by decide +kernel
private theorem q10_11 : CornerOK .c10 [3,6,24] := by decide +kernel
private theorem q10_12 : CornerOK .c10 [4,5,25] := by decide +kernel
private theorem q10_13 : CornerOK .c10 [4,6,26] := by decide +kernel
private theorem q10_14 : CornerOK .c10 [7,9,14] := by decide +kernel
private theorem q10_15 : CornerOK .c10 [7,10,15] := by decide +kernel
private theorem q10_16 : CornerOK .c10 [7,12,17] := by decide +kernel
private theorem q10_17 : CornerOK .c10 [8,9,18] := by decide +kernel
private theorem q10_18 : CornerOK .c10 [8,10,19] := by decide +kernel
private theorem q10_19 : CornerOK .c10 [8,12,21] := by decide +kernel
private theorem q10_20 : CornerOK .c10 [9,10,22] := by decide +kernel
private theorem q10_21 : CornerOK .c10 [9,11,23] := by decide +kernel
private theorem q10_22 : CornerOK .c10 [10,11,25] := by decide +kernel
private theorem q10_23 : CornerOK .c10 [11,12,27] := by decide +kernel
private theorem q10_24 : CornerOK .c10 [13,14,18] := by decide +kernel
private theorem q10_25 : CornerOK .c10 [13,15,19] := by decide +kernel
private theorem q10_26 : CornerOK .c10 [13,16,20] := by decide +kernel
private theorem q10_27 : CornerOK .c10 [14,16,23] := by decide +kernel
private theorem q10_28 : CornerOK .c10 [14,17,24] := by decide +kernel
private theorem q10_29 : CornerOK .c10 [15,16,25] := by decide +kernel
private theorem q10_30 : CornerOK .c10 [15,17,26] := by decide +kernel
private theorem q10_31 : CornerOK .c10 [18,21,24] := by decide +kernel
private theorem q10_32 : CornerOK .c10 [19,21,26] := by decide +kernel
private theorem q10_33 : CornerOK .c10 [20,21,27] := by decide +kernel
private theorem q10_34 : CornerOK .c10 [23,24,27] := by decide +kernel
private theorem q10_35 : CornerOK .c10 [25,26,27] := by decide +kernel
private theorem qs10 : ∀ q ∈ (stage .c10).model.clauses, CornerOK .c10 q :=
  (all_cons q10_0 (all_cons q10_1 (all_cons q10_2 (all_cons q10_3 (all_cons q10_4 (all_cons q10_5 (all_cons q10_6 (all_cons q10_7 (all_cons q10_8 (all_cons q10_9 (all_cons q10_10 (all_cons q10_11 (all_cons q10_12 (all_cons q10_13 (all_cons q10_14 (all_cons q10_15 (all_cons q10_16 (all_cons q10_17 (all_cons q10_18 (all_cons q10_19 (all_cons q10_20 (all_cons q10_21 (all_cons q10_22 (all_cons q10_23 (all_cons q10_24 (all_cons q10_25 (all_cons q10_26 (all_cons q10_27 (all_cons q10_28 (all_cons q10_29 (all_cons q10_30 (all_cons q10_31 (all_cons q10_32 (all_cons q10_33 (all_cons q10_34 (all_cons q10_35 all_nil))))))))))))))))))))))))))))))))))))
private theorem ms10 : ∀ r ∈ (stage .c10).maps, MapOK .c10 r :=
  all_nil
private theorem reg10 : Registered (stage .c10) := by
  refine ⟨shape8.1,shape8.2,?_,ms10⟩
  rw [← (LinkGeometry.checked .c10).2.2.1]
  exact qs10

private theorem q11_0 : CornerOK .c11 [0,1,8] := by decide +kernel
private theorem q11_1 : CornerOK .c11 [0,2,9] := by decide +kernel
private theorem q11_2 : CornerOK .c11 [0,6,13] := by decide +kernel
private theorem q11_3 : CornerOK .c11 [1,3,16] := by decide +kernel
private theorem q11_4 : CornerOK .c11 [1,4,17] := by decide +kernel
private theorem q11_5 : CornerOK .c11 [1,5,18] := by decide +kernel
private theorem q11_6 : CornerOK .c11 [1,7,20] := by decide +kernel
private theorem q11_7 : CornerOK .c11 [2,3,21] := by decide +kernel
private theorem q11_8 : CornerOK .c11 [2,4,22] := by decide +kernel
private theorem q11_9 : CornerOK .c11 [2,5,23] := by decide +kernel
private theorem q11_10 : CornerOK .c11 [2,7,25] := by decide +kernel
private theorem q11_11 : CornerOK .c11 [3,4,26] := by decide +kernel
private theorem q11_12 : CornerOK .c11 [3,5,27] := by decide +kernel
private theorem q11_13 : CornerOK .c11 [3,6,28] := by decide +kernel
private theorem q11_14 : CornerOK .c11 [4,5,30] := by decide +kernel
private theorem q11_15 : CornerOK .c11 [4,6,31] := by decide +kernel
private theorem q11_16 : CornerOK .c11 [5,6,33] := by decide +kernel
private theorem q11_17 : CornerOK .c11 [6,7,35] := by decide +kernel
private theorem q11_18 : CornerOK .c11 [8,10,16] := by decide +kernel
private theorem q11_19 : CornerOK .c11 [8,11,17] := by decide +kernel
private theorem q11_20 : CornerOK .c11 [8,12,18] := by decide +kernel
private theorem q11_21 : CornerOK .c11 [8,14,20] := by decide +kernel
private theorem q11_22 : CornerOK .c11 [9,10,21] := by decide +kernel
private theorem q11_23 : CornerOK .c11 [9,11,22] := by decide +kernel
private theorem q11_24 : CornerOK .c11 [9,12,23] := by decide +kernel
private theorem q11_25 : CornerOK .c11 [9,14,25] := by decide +kernel
private theorem q11_26 : CornerOK .c11 [10,11,26] := by decide +kernel
private theorem q11_27 : CornerOK .c11 [10,12,27] := by decide +kernel
private theorem q11_28 : CornerOK .c11 [10,13,28] := by decide +kernel
private theorem q11_29 : CornerOK .c11 [11,12,30] := by decide +kernel
private theorem q11_30 : CornerOK .c11 [11,13,31] := by decide +kernel
private theorem q11_31 : CornerOK .c11 [12,13,33] := by decide +kernel
private theorem q11_32 : CornerOK .c11 [13,14,35] := by decide +kernel
private theorem q11_33 : CornerOK .c11 [15,16,21] := by decide +kernel
private theorem q11_34 : CornerOK .c11 [15,17,22] := by decide +kernel
private theorem q11_35 : CornerOK .c11 [15,18,23] := by decide +kernel
private theorem q11_36 : CornerOK .c11 [16,19,28] := by decide +kernel
private theorem q11_37 : CornerOK .c11 [16,20,29] := by decide +kernel
private theorem q11_38 : CornerOK .c11 [17,19,31] := by decide +kernel
private theorem q11_39 : CornerOK .c11 [17,20,32] := by decide +kernel
private theorem q11_40 : CornerOK .c11 [18,19,33] := by decide +kernel
private theorem q11_41 : CornerOK .c11 [18,20,34] := by decide +kernel
private theorem q11_42 : CornerOK .c11 [21,24,28] := by decide +kernel
private theorem q11_43 : CornerOK .c11 [21,25,29] := by decide +kernel
private theorem q11_44 : CornerOK .c11 [22,24,31] := by decide +kernel
private theorem q11_45 : CornerOK .c11 [22,25,32] := by decide +kernel
private theorem q11_46 : CornerOK .c11 [23,24,33] := by decide +kernel
private theorem q11_47 : CornerOK .c11 [23,25,34] := by decide +kernel
private theorem q11_48 : CornerOK .c11 [26,29,32] := by decide +kernel
private theorem q11_49 : CornerOK .c11 [27,29,34] := by decide +kernel
private theorem q11_50 : CornerOK .c11 [28,29,35] := by decide +kernel
private theorem q11_51 : CornerOK .c11 [30,32,34] := by decide +kernel
private theorem q11_52 : CornerOK .c11 [31,32,35] := by decide +kernel
private theorem q11_53 : CornerOK .c11 [33,34,35] := by decide +kernel
private theorem qs11 : ∀ q ∈ (stage .c11).model.clauses, CornerOK .c11 q :=
  (all_cons q11_0 (all_cons q11_1 (all_cons q11_2 (all_cons q11_3 (all_cons q11_4 (all_cons q11_5 (all_cons q11_6 (all_cons q11_7 (all_cons q11_8 (all_cons q11_9 (all_cons q11_10 (all_cons q11_11 (all_cons q11_12 (all_cons q11_13 (all_cons q11_14 (all_cons q11_15 (all_cons q11_16 (all_cons q11_17 (all_cons q11_18 (all_cons q11_19 (all_cons q11_20 (all_cons q11_21 (all_cons q11_22 (all_cons q11_23 (all_cons q11_24 (all_cons q11_25 (all_cons q11_26 (all_cons q11_27 (all_cons q11_28 (all_cons q11_29 (all_cons q11_30 (all_cons q11_31 (all_cons q11_32 (all_cons q11_33 (all_cons q11_34 (all_cons q11_35 (all_cons q11_36 (all_cons q11_37 (all_cons q11_38 (all_cons q11_39 (all_cons q11_40 (all_cons q11_41 (all_cons q11_42 (all_cons q11_43 (all_cons q11_44 (all_cons q11_45 (all_cons q11_46 (all_cons q11_47 (all_cons q11_48 (all_cons q11_49 (all_cons q11_50 (all_cons q11_51 (all_cons q11_52 (all_cons q11_53 all_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem ms11 : ∀ r ∈ (stage .c11).maps, MapOK .c11 r :=
  all_nil
private theorem reg11 : Registered (stage .c11) := by
  refine ⟨shape9.1,shape9.2,?_,ms11⟩
  rw [← (LinkGeometry.checked .c11).2.2.1]
  exact qs11

private theorem q12_0 : CornerOK .c12 [0,1,8] := by decide +kernel
private theorem q12_1 : CornerOK .c12 [0,2,9] := by decide +kernel
private theorem q12_2 : CornerOK .c12 [0,6,13] := by decide +kernel
private theorem q12_3 : CornerOK .c12 [1,3,16] := by decide +kernel
private theorem q12_4 : CornerOK .c12 [1,4,17] := by decide +kernel
private theorem q12_5 : CornerOK .c12 [1,5,18] := by decide +kernel
private theorem q12_6 : CornerOK .c12 [1,7,20] := by decide +kernel
private theorem q12_7 : CornerOK .c12 [2,3,21] := by decide +kernel
private theorem q12_8 : CornerOK .c12 [2,4,22] := by decide +kernel
private theorem q12_9 : CornerOK .c12 [2,5,23] := by decide +kernel
private theorem q12_10 : CornerOK .c12 [2,7,25] := by decide +kernel
private theorem q12_11 : CornerOK .c12 [3,4,26] := by decide +kernel
private theorem q12_12 : CornerOK .c12 [3,5,27] := by decide +kernel
private theorem q12_13 : CornerOK .c12 [3,7,29] := by decide +kernel
private theorem q12_14 : CornerOK .c12 [4,5,30] := by decide +kernel
private theorem q12_15 : CornerOK .c12 [4,6,31] := by decide +kernel
private theorem q12_16 : CornerOK .c12 [5,6,33] := by decide +kernel
private theorem q12_17 : CornerOK .c12 [6,7,35] := by decide +kernel
private theorem q12_18 : CornerOK .c12 [8,10,16] := by decide +kernel
private theorem q12_19 : CornerOK .c12 [8,11,17] := by decide +kernel
private theorem q12_20 : CornerOK .c12 [8,12,18] := by decide +kernel
private theorem q12_21 : CornerOK .c12 [8,14,20] := by decide +kernel
private theorem q12_22 : CornerOK .c12 [9,10,21] := by decide +kernel
private theorem q12_23 : CornerOK .c12 [9,11,22] := by decide +kernel
private theorem q12_24 : CornerOK .c12 [9,12,23] := by decide +kernel
private theorem q12_25 : CornerOK .c12 [9,14,25] := by decide +kernel
private theorem q12_26 : CornerOK .c12 [10,11,26] := by decide +kernel
private theorem q12_27 : CornerOK .c12 [10,12,27] := by decide +kernel
private theorem q12_28 : CornerOK .c12 [10,14,29] := by decide +kernel
private theorem q12_29 : CornerOK .c12 [11,12,30] := by decide +kernel
private theorem q12_30 : CornerOK .c12 [11,13,31] := by decide +kernel
private theorem q12_31 : CornerOK .c12 [12,13,33] := by decide +kernel
private theorem q12_32 : CornerOK .c12 [13,14,35] := by decide +kernel
private theorem q12_33 : CornerOK .c12 [15,16,21] := by decide +kernel
private theorem q12_34 : CornerOK .c12 [15,17,22] := by decide +kernel
private theorem q12_35 : CornerOK .c12 [15,18,23] := by decide +kernel
private theorem q12_36 : CornerOK .c12 [16,19,28] := by decide +kernel
private theorem q12_37 : CornerOK .c12 [17,19,31] := by decide +kernel
private theorem q12_38 : CornerOK .c12 [17,20,32] := by decide +kernel
private theorem q12_39 : CornerOK .c12 [18,19,33] := by decide +kernel
private theorem q12_40 : CornerOK .c12 [18,20,34] := by decide +kernel
private theorem q12_41 : CornerOK .c12 [19,20,35] := by decide +kernel
private theorem q12_42 : CornerOK .c12 [21,24,28] := by decide +kernel
private theorem q12_43 : CornerOK .c12 [22,24,31] := by decide +kernel
private theorem q12_44 : CornerOK .c12 [22,25,32] := by decide +kernel
private theorem q12_45 : CornerOK .c12 [23,24,33] := by decide +kernel
private theorem q12_46 : CornerOK .c12 [23,25,34] := by decide +kernel
private theorem q12_47 : CornerOK .c12 [24,25,35] := by decide +kernel
private theorem q12_48 : CornerOK .c12 [26,28,31] := by decide +kernel
private theorem q12_49 : CornerOK .c12 [26,29,32] := by decide +kernel
private theorem q12_50 : CornerOK .c12 [27,28,33] := by decide +kernel
private theorem q12_51 : CornerOK .c12 [27,29,34] := by decide +kernel
private theorem q12_52 : CornerOK .c12 [28,29,35] := by decide +kernel
private theorem q12_53 : CornerOK .c12 [30,32,34] := by decide +kernel
private theorem qs12 : ∀ q ∈ (stage .c12).model.clauses, CornerOK .c12 q :=
  (all_cons q12_0 (all_cons q12_1 (all_cons q12_2 (all_cons q12_3 (all_cons q12_4 (all_cons q12_5 (all_cons q12_6 (all_cons q12_7 (all_cons q12_8 (all_cons q12_9 (all_cons q12_10 (all_cons q12_11 (all_cons q12_12 (all_cons q12_13 (all_cons q12_14 (all_cons q12_15 (all_cons q12_16 (all_cons q12_17 (all_cons q12_18 (all_cons q12_19 (all_cons q12_20 (all_cons q12_21 (all_cons q12_22 (all_cons q12_23 (all_cons q12_24 (all_cons q12_25 (all_cons q12_26 (all_cons q12_27 (all_cons q12_28 (all_cons q12_29 (all_cons q12_30 (all_cons q12_31 (all_cons q12_32 (all_cons q12_33 (all_cons q12_34 (all_cons q12_35 (all_cons q12_36 (all_cons q12_37 (all_cons q12_38 (all_cons q12_39 (all_cons q12_40 (all_cons q12_41 (all_cons q12_42 (all_cons q12_43 (all_cons q12_44 (all_cons q12_45 (all_cons q12_46 (all_cons q12_47 (all_cons q12_48 (all_cons q12_49 (all_cons q12_50 (all_cons q12_51 (all_cons q12_52 (all_cons q12_53 all_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem ms12 : ∀ r ∈ (stage .c12).maps, MapOK .c12 r :=
  all_nil
private theorem reg12 : Registered (stage .c12) := by
  refine ⟨shape9.1,shape9.2,?_,ms12⟩
  rw [← (LinkGeometry.checked .c12).2.2.1]
  exact qs12

theorem registered (id : CaseID) : Registered (stage id) := by
  cases id with
  | c0 => exact reg0
  | c1 => exact reg1
  | c2 => exact reg2
  | c3 => exact reg3
  | c4 => exact reg4
  | c5 => exact reg5
  | c6 => exact reg6
  | c7 => exact reg7
  | c8 => exact reg8
  | c9 => exact reg9
  | c10 => exact reg10
  | c11 => exact reg11
  | c12 => exact reg12

#print axioms registered
end FleetHelpers.RegisteredLinks
