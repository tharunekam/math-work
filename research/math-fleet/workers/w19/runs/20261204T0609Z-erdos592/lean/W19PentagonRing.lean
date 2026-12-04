/- SPDX-License-Identifier: Apache-2.0
Ten forbidden labelled six-cycles, with a single split on the edge (6,9).
-/
import W19RingEmbedding
namespace W19PentagonRing

private theorem cycle71 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : G.Adj 0 1)
    (h1 : ¬G.Adj 0 3)
    (h2 : ¬G.Adj 0 4)
    (h3 : G.Adj 0 8)
    (h4 : ¬G.Adj 0 14)
    (h5 : ¬G.Adj 1 3)
    (h6 : ¬G.Adj 1 4)
    (h7 : ¬G.Adj 1 8)
    (h8 : G.Adj 1 14)
    (h9 : G.Adj 3 4)
    (h10 : G.Adj 3 8)
    (h11 : ¬G.Adj 3 14)
    (h12 : ¬G.Adj 4 8)
    (h13 : G.Adj 4 14)
    (h14 : ¬G.Adj 8 14)
    : False :=
  missing (hexOf G ![0,1,14,4,3,8] (by decide)
    h0 h8 h13.symm h9.symm h10 h3.symm
    h4 h2 h1 h6 h5 h7 (fun edge => h11 edge.symm) (fun edge => h14 edge.symm) h12)

private theorem cycle72 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : G.Adj 0 1)
    (h1 : ¬G.Adj 0 3)
    (h2 : ¬G.Adj 0 4)
    (h3 : G.Adj 0 9)
    (h4 : ¬G.Adj 0 13)
    (h5 : ¬G.Adj 1 3)
    (h6 : ¬G.Adj 1 4)
    (h7 : ¬G.Adj 1 9)
    (h8 : G.Adj 1 13)
    (h9 : G.Adj 3 4)
    (h10 : ¬G.Adj 3 9)
    (h11 : G.Adj 3 13)
    (h12 : G.Adj 4 9)
    (h13 : ¬G.Adj 4 13)
    (h14 : ¬G.Adj 9 13)
    : False :=
  missing (hexOf G ![0,1,13,3,4,9] (by decide)
    h0 h8 h11.symm h9 h12 h3.symm
    h4 h1 h2 h5 h6 h7 (fun edge => h13 edge.symm) (fun edge => h14 edge.symm) h10)

private theorem cycle73 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : G.Adj 0 1)
    (h1 : ¬G.Adj 0 5)
    (h2 : ¬G.Adj 0 6)
    (h3 : G.Adj 0 11)
    (h4 : ¬G.Adj 0 15)
    (h5 : ¬G.Adj 1 5)
    (h6 : ¬G.Adj 1 6)
    (h7 : ¬G.Adj 1 11)
    (h8 : G.Adj 1 15)
    (h9 : G.Adj 5 6)
    (h10 : ¬G.Adj 5 11)
    (h11 : G.Adj 5 15)
    (h12 : G.Adj 6 11)
    (h13 : ¬G.Adj 6 15)
    (h14 : ¬G.Adj 11 15)
    : False :=
  missing (hexOf G ![0,1,15,5,6,11] (by decide)
    h0 h8 h11.symm h9 h12 h3.symm
    h4 h1 h2 h5 h6 h7 (fun edge => h13 edge.symm) (fun edge => h14 edge.symm) h10)

private theorem cycle74 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : ¬G.Adj 0 2)
    (h1 : ¬G.Adj 0 3)
    (h2 : ¬G.Adj 0 6)
    (h3 : G.Adj 0 8)
    (h4 : G.Adj 0 11)
    (h5 : G.Adj 2 3)
    (h6 : G.Adj 2 6)
    (h7 : ¬G.Adj 2 8)
    (h8 : ¬G.Adj 2 11)
    (h9 : ¬G.Adj 3 6)
    (h10 : G.Adj 3 8)
    (h11 : ¬G.Adj 3 11)
    (h12 : ¬G.Adj 6 8)
    (h13 : G.Adj 6 11)
    (h14 : ¬G.Adj 8 11)
    : False :=
  missing (hexOf G ![0,8,3,2,6,11] (by decide)
    h3 h10.symm h5.symm h6 h13 h4.symm
    h1 h0 h2 (fun edge => h7 edge.symm) (fun edge => h12 edge.symm) h14 h9 h11 h8)

private theorem cycle75 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : ¬G.Adj 0 4)
    (h1 : ¬G.Adj 0 5)
    (h2 : ¬G.Adj 0 6)
    (h3 : G.Adj 0 9)
    (h4 : G.Adj 0 11)
    (h5 : G.Adj 4 5)
    (h6 : ¬G.Adj 4 6)
    (h7 : G.Adj 4 9)
    (h8 : ¬G.Adj 4 11)
    (h9 : G.Adj 5 6)
    (h10 : ¬G.Adj 5 9)
    (h11 : ¬G.Adj 5 11)
    (h12 : ¬G.Adj 6 9)
    (h13 : G.Adj 6 11)
    (h14 : ¬G.Adj 9 11)
    : False :=
  missing (hexOf G ![0,9,4,5,6,11] (by decide)
    h3 h7.symm h5 h9 h13 h4.symm
    h0 h1 h2 (fun edge => h10 edge.symm) (fun edge => h12 edge.symm) h14 h6 h8 h11)

private theorem cycle76 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : ¬G.Adj 1 2)
    (h1 : ¬G.Adj 1 3)
    (h2 : ¬G.Adj 1 6)
    (h3 : G.Adj 1 13)
    (h4 : G.Adj 1 16)
    (h5 : G.Adj 2 3)
    (h6 : G.Adj 2 6)
    (h7 : ¬G.Adj 2 13)
    (h8 : ¬G.Adj 2 16)
    (h9 : ¬G.Adj 3 6)
    (h10 : G.Adj 3 13)
    (h11 : ¬G.Adj 3 16)
    (h12 : ¬G.Adj 6 13)
    (h13 : G.Adj 6 16)
    (h14 : ¬G.Adj 13 16)
    : False :=
  missing (hexOf G ![1,13,3,2,6,16] (by decide)
    h3 h10.symm h5.symm h6 h13 h4.symm
    h1 h0 h2 (fun edge => h7 edge.symm) (fun edge => h12 edge.symm) h14 h9 h11 h8)

private theorem cycle77 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : ¬G.Adj 1 3)
    (h1 : ¬G.Adj 1 4)
    (h2 : ¬G.Adj 1 5)
    (h3 : G.Adj 1 13)
    (h4 : G.Adj 1 15)
    (h5 : G.Adj 3 4)
    (h6 : ¬G.Adj 3 5)
    (h7 : G.Adj 3 13)
    (h8 : ¬G.Adj 3 15)
    (h9 : G.Adj 4 5)
    (h10 : ¬G.Adj 4 13)
    (h11 : ¬G.Adj 4 15)
    (h12 : ¬G.Adj 5 13)
    (h13 : G.Adj 5 15)
    (h14 : ¬G.Adj 13 15)
    : False :=
  missing (hexOf G ![1,13,3,4,5,15] (by decide)
    h3 h7.symm h5 h9 h13 h4.symm
    h0 h1 h2 (fun edge => h10 edge.symm) (fun edge => h12 edge.symm) h14 h6 h8 h11)

private theorem cycle78 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : ¬G.Adj 1 4)
    (h1 : ¬G.Adj 1 5)
    (h2 : ¬G.Adj 1 6)
    (h3 : G.Adj 1 14)
    (h4 : G.Adj 1 16)
    (h5 : G.Adj 4 5)
    (h6 : ¬G.Adj 4 6)
    (h7 : G.Adj 4 14)
    (h8 : ¬G.Adj 4 16)
    (h9 : G.Adj 5 6)
    (h10 : ¬G.Adj 5 14)
    (h11 : ¬G.Adj 5 16)
    (h12 : ¬G.Adj 6 14)
    (h13 : G.Adj 6 16)
    (h14 : ¬G.Adj 14 16)
    : False :=
  missing (hexOf G ![1,14,4,5,6,16] (by decide)
    h3 h7.symm h5 h9 h13 h4.symm
    h0 h1 h2 (fun edge => h10 edge.symm) (fun edge => h12 edge.symm) h14 h6 h8 h11)

private theorem cycle79 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : G.Adj 0 1)
    (h1 : ¬G.Adj 0 3)
    (h2 : ¬G.Adj 0 4)
    (h3 : G.Adj 0 11)
    (h4 : ¬G.Adj 0 13)
    (h5 : ¬G.Adj 1 3)
    (h6 : ¬G.Adj 1 4)
    (h7 : ¬G.Adj 1 11)
    (h8 : G.Adj 1 13)
    (h9 : G.Adj 3 4)
    (h10 : ¬G.Adj 3 11)
    (h11 : G.Adj 3 13)
    (h12 : G.Adj 4 11)
    (h13 : ¬G.Adj 4 13)
    (h14 : ¬G.Adj 11 13)
    : False :=
  missing (hexOf G ![0,1,13,3,4,11] (by decide)
    h0 h8 h11.symm h9 h12 h3.symm
    h4 h1 h2 h5 h6 h7 (fun edge => h13 edge.symm) (fun edge => h14 edge.symm) h10)

private theorem cycle80 (G : SimpleGraph (Fin 17)) (missing : ¬Nonempty ((SimpleGraph.cycleGraph 6) ↪g G))
    (h0 : G.Adj 0 1)
    (h1 : ¬G.Adj 0 5)
    (h2 : ¬G.Adj 0 6)
    (h3 : G.Adj 0 11)
    (h4 : ¬G.Adj 0 13)
    (h5 : ¬G.Adj 1 5)
    (h6 : ¬G.Adj 1 6)
    (h7 : ¬G.Adj 1 11)
    (h8 : G.Adj 1 13)
    (h9 : G.Adj 5 6)
    (h10 : ¬G.Adj 5 11)
    (h11 : G.Adj 5 13)
    (h12 : G.Adj 6 11)
    (h13 : ¬G.Adj 6 13)
    (h14 : ¬G.Adj 11 13)
    : False :=
  missing (hexOf G ![0,1,13,5,6,11] (by decide)
    h0 h8 h11.symm h9 h12 h3.symm
    h4 h1 h2 h5 h6 h7 (fun edge => h13 edge.symm) (fun edge => h14 edge.symm) h10)

/-- A pentagon of opposite vertices of pentagons over the same edge forces an induced six-cycle. -/
theorem hexagon (G : SimpleGraph (Fin 17)) (free : G.CliqueFree 3)
    (legs : ∀ i : Fin 5,G.Adj 0 (x i) ∧ G.Adj (x i) (c i) ∧ G.Adj (c i) (z i) ∧ G.Adj (z i) 1)
    (ab : G.Adj 0 1) (outer : ∀ i : Fin 5,G.Adj (c i) (c (i+1))) :
    Nonempty ((SimpleGraph.cycleGraph 6) ↪g G) := by
  by_contra missing
  have yes0_1 : G.Adj 0 1 := ab
  have yes0_7 : G.Adj 0 7 := (legs 0).1
  have yes1_12 : G.Adj 1 12 := (legs 0).2.2.2.symm
  have yes2_12 : G.Adj 2 12 := (legs 0).2.2.1
  have yes2_7 : G.Adj 2 7 := (legs 0).2.1.symm
  have yes0_8 : G.Adj 0 8 := (legs 1).1
  have yes1_13 : G.Adj 1 13 := (legs 1).2.2.2.symm
  have yes3_13 : G.Adj 3 13 := (legs 1).2.2.1
  have yes3_8 : G.Adj 3 8 := (legs 1).2.1.symm
  have yes0_9 : G.Adj 0 9 := (legs 2).1
  have yes1_14 : G.Adj 1 14 := (legs 2).2.2.2.symm
  have yes4_14 : G.Adj 4 14 := (legs 2).2.2.1
  have yes4_9 : G.Adj 4 9 := (legs 2).2.1.symm
  have yes0_10 : G.Adj 0 10 := (legs 3).1
  have yes1_15 : G.Adj 1 15 := (legs 3).2.2.2.symm
  have yes5_15 : G.Adj 5 15 := (legs 3).2.2.1
  have yes5_10 : G.Adj 5 10 := (legs 3).2.1.symm
  have yes0_11 : G.Adj 0 11 := (legs 4).1
  have yes1_16 : G.Adj 1 16 := (legs 4).2.2.2.symm
  have yes6_16 : G.Adj 6 16 := (legs 4).2.2.1
  have yes6_11 : G.Adj 6 11 := (legs 4).2.1.symm
  have yes2_3 : G.Adj 2 3 := (outer 0)
  have yes2_6 : G.Adj 2 6 := (outer 4).symm
  have yes3_4 : G.Adj 3 4 := (outer 1)
  have yes4_5 : G.Adj 4 5 := (outer 2)
  have yes5_6 : G.Adj 5 6 := (outer 3)
  have no1_8 : ¬G.Adj 1 8 := fun contra => triangle free yes0_1 yes0_8 contra
  have no1_9 : ¬G.Adj 1 9 := fun contra => triangle free yes0_1 yes0_9 contra
  have no1_11 : ¬G.Adj 1 11 := fun contra => triangle free yes0_1 yes0_11 contra
  have no0_13 : ¬G.Adj 0 13 := fun contra => triangle free yes0_1 contra yes1_13
  have no0_14 : ¬G.Adj 0 14 := fun contra => triangle free yes0_1 contra yes1_14
  have no0_15 : ¬G.Adj 0 15 := fun contra => triangle free yes0_1 contra yes1_15
  have no0_2 : ¬G.Adj 0 2 := fun contra => triangle free contra yes0_7 yes2_7
  have no0_3 : ¬G.Adj 0 3 := fun contra => triangle free contra yes0_8 yes3_8
  have no0_4 : ¬G.Adj 0 4 := fun contra => triangle free contra yes0_9 yes4_9
  have no0_5 : ¬G.Adj 0 5 := fun contra => triangle free contra yes0_10 yes5_10
  have no0_6 : ¬G.Adj 0 6 := fun contra => triangle free contra yes0_11 yes6_11
  have no8_11 : ¬G.Adj 8 11 := fun contra => triangle free yes0_8 yes0_11 contra
  have no9_11 : ¬G.Adj 9 11 := fun contra => triangle free yes0_9 yes0_11 contra
  have no1_2 : ¬G.Adj 1 2 := fun contra => triangle free contra yes1_12 yes2_12
  have no1_3 : ¬G.Adj 1 3 := fun contra => triangle free contra yes1_13 yes3_13
  have no1_4 : ¬G.Adj 1 4 := fun contra => triangle free contra yes1_14 yes4_14
  have no1_5 : ¬G.Adj 1 5 := fun contra => triangle free contra yes1_15 yes5_15
  have no1_6 : ¬G.Adj 1 6 := fun contra => triangle free contra yes1_16 yes6_16
  have no13_15 : ¬G.Adj 13 15 := fun contra => triangle free yes1_13 yes1_15 contra
  have no13_16 : ¬G.Adj 13 16 := fun contra => triangle free yes1_13 yes1_16 contra
  have no14_16 : ¬G.Adj 14 16 := fun contra => triangle free yes1_14 yes1_16 contra
  have no3_6 : ¬G.Adj 3 6 := fun contra => triangle free yes2_3 yes2_6 contra
  have no2_8 : ¬G.Adj 2 8 := fun contra => triangle free yes2_3 contra yes3_8
  have no2_13 : ¬G.Adj 2 13 := fun contra => triangle free yes2_3 contra yes3_13
  have no2_11 : ¬G.Adj 2 11 := fun contra => triangle free yes2_6 contra yes6_11
  have no2_16 : ¬G.Adj 2 16 := fun contra => triangle free yes2_6 contra yes6_16
  have no3_5 : ¬G.Adj 3 5 := fun contra => triangle free yes3_4 contra yes4_5
  have no4_8 : ¬G.Adj 4 8 := fun contra => triangle free yes3_4 yes3_8 contra
  have no3_9 : ¬G.Adj 3 9 := fun contra => triangle free yes3_4 contra yes4_9
  have no4_13 : ¬G.Adj 4 13 := fun contra => triangle free yes3_4 yes3_13 contra
  have no3_14 : ¬G.Adj 3 14 := fun contra => triangle free yes3_4 contra yes4_14
  have no4_6 : ¬G.Adj 4 6 := fun contra => triangle free yes4_5 contra yes5_6
  have no5_9 : ¬G.Adj 5 9 := fun contra => triangle free yes4_5 yes4_9 contra
  have no5_14 : ¬G.Adj 5 14 := fun contra => triangle free yes4_5 yes4_14 contra
  have no4_15 : ¬G.Adj 4 15 := fun contra => triangle free yes4_5 contra yes5_15
  have no5_11 : ¬G.Adj 5 11 := fun contra => triangle free yes5_6 contra yes6_11
  have no6_15 : ¬G.Adj 6 15 := fun contra => triangle free yes5_6 yes5_15 contra
  have no5_16 : ¬G.Adj 5 16 := fun contra => triangle free yes5_6 contra yes6_16
  have yes8_14 : G.Adj 8 14 := Classical.not_not.mp (fun contra => cycle71 G missing yes0_1 no0_3 no0_4 yes0_8 no0_14 no1_3 no1_4 no1_8 yes1_14 yes3_4 yes3_8 no3_14 no4_8 yes4_14 contra)
  have yes9_13 : G.Adj 9 13 := Classical.not_not.mp (fun contra => cycle72 G missing yes0_1 no0_3 no0_4 yes0_9 no0_13 no1_3 no1_4 no1_9 yes1_13 yes3_4 no3_9 yes3_13 yes4_9 no4_13 contra)
  have yes11_15 : G.Adj 11 15 := Classical.not_not.mp (fun contra => cycle73 G missing yes0_1 no0_5 no0_6 yes0_11 no0_15 no1_5 no1_6 no1_11 yes1_15 yes5_6 no5_11 yes5_15 yes6_11 no6_15 contra)
  by_cases yes6_9 : G.Adj 6 9
  ·
    have no6_13 : ¬G.Adj 6 13 := fun contra => triangle free yes6_9 contra yes9_13
    have yes3_16 : G.Adj 3 16 := Classical.not_not.mp (fun contra => cycle76 G missing no1_2 no1_3 no1_6 yes1_13 yes1_16 yes2_3 yes2_6 no2_13 no2_16 no3_6 yes3_13 contra no6_13 yes6_16 no13_16)
    have no4_16 : ¬G.Adj 4 16 := fun contra => triangle free yes3_4 yes3_16 contra
    have yes6_14 : G.Adj 6 14 := Classical.not_not.mp (fun contra => cycle78 G missing no1_4 no1_5 no1_6 yes1_14 yes1_16 yes4_5 no4_6 yes4_14 no4_16 yes5_6 no5_14 no5_16 contra yes6_16 no14_16)
    have no6_8 : ¬G.Adj 6 8 := fun contra => triangle free contra yes6_14 yes8_14
    have yes3_11 : G.Adj 3 11 := Classical.not_not.mp (fun contra => cycle74 G missing no0_2 no0_3 no0_6 yes0_8 yes0_11 yes2_3 yes2_6 no2_8 no2_11 no3_6 yes3_8 contra no6_8 yes6_11 no8_11)
    have no4_11 : ¬G.Adj 4 11 := fun contra => triangle free yes3_4 yes3_11 contra
    have no11_13 : ¬G.Adj 11 13 := fun contra => triangle free yes3_11 yes3_13 contra
    have no3_15 : ¬G.Adj 3 15 := fun contra => triangle free yes3_11 contra yes11_15
    have yes5_13 : G.Adj 5 13 := Classical.not_not.mp (fun contra => cycle77 G missing no1_3 no1_4 no1_5 yes1_13 yes1_15 yes3_4 no3_5 yes3_13 no3_15 yes4_5 no4_13 no4_15 contra yes5_15 no13_15)
    exact cycle80 G missing yes0_1 no0_5 no0_6 yes0_11 no0_13 no1_5 no1_6 no1_11 yes1_13 yes5_6 no5_11 yes5_13 yes6_11 no6_13 no11_13
  · have no6_9 : ¬G.Adj 6 9 := yes6_9
    have yes4_11 : G.Adj 4 11 := Classical.not_not.mp (fun contra => cycle75 G missing no0_4 no0_5 no0_6 yes0_9 yes0_11 yes4_5 no4_6 yes4_9 contra yes5_6 no5_9 no5_11 no6_9 yes6_11 no9_11)
    have no3_11 : ¬G.Adj 3 11 := fun contra => triangle free yes3_4 contra yes4_11
    have yes6_8 : G.Adj 6 8 := Classical.not_not.mp (fun contra => cycle74 G missing no0_2 no0_3 no0_6 yes0_8 yes0_11 yes2_3 yes2_6 no2_8 no2_11 no3_6 yes3_8 no3_11 contra yes6_11 no8_11)
    have yes11_13 : G.Adj 11 13 := Classical.not_not.mp (fun contra => cycle79 G missing yes0_1 no0_3 no0_4 yes0_11 no0_13 no1_3 no1_4 no1_11 yes1_13 yes3_4 no3_11 yes3_13 yes4_11 no4_13 contra)
    have no6_14 : ¬G.Adj 6 14 := fun contra => triangle free yes6_8 contra yes8_14
    have no6_13 : ¬G.Adj 6 13 := fun contra => triangle free yes6_11 contra yes11_13
    have yes3_16 : G.Adj 3 16 := Classical.not_not.mp (fun contra => cycle76 G missing no1_2 no1_3 no1_6 yes1_13 yes1_16 yes2_3 yes2_6 no2_13 no2_16 no3_6 yes3_13 contra no6_13 yes6_16 no13_16)
    have yes4_16 : G.Adj 4 16 := Classical.not_not.mp (fun contra => cycle78 G missing no1_4 no1_5 no1_6 yes1_14 yes1_16 yes4_5 no4_6 yes4_14 contra yes5_6 no5_14 no5_16 no6_14 yes6_16 no14_16)
    exact triangle free yes3_4 yes3_16 yes4_16

end W19PentagonRing
