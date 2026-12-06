import W868Draft.EndpointQuotient
import W868Draft.FoldRefutation

/-!
The graph is line 524 of Olivier Lalonde's census of edge-5-critical graphs
on 11 vertices, graph6 J?`DQnrNvx_. Its 29 edges are indexed lexicographically.
The kernel checks the explicit K₄-free realization and exhausts three-colour
assignments. The census is needed only for the separate lower-bound argument.
-/
namespace W868.SmallestNonfold

open SimpleGraph Erdos595Research.EndpointQuotient W868.FoldCertificate

private def rows : Fin 11 → ℕ := ![1360, 1440, 1856, 1920, 1601, 1666, 917, 874, 1231, 1276, 831]
private def adjacency (x y : Fin 11) : Bool := (rows x).testBit y.val

private def host : SimpleGraph (Fin 11) where
  Adj x y := adjacency x y = true
  symm := ⟨by
    have eq : ∀ x y, adjacency x y = adjacency y x := by decide
    intro x y h
    exact (eq y x).trans h⟩
  loopless := ⟨by
    have diag : ∀ x, adjacency x x = false := by decide
    intro x e
    rw [diag] at e
    cases e⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem free : host.CliqueFree 4 := by
  have test : ∀ a b c d : Fin 11, adjacency a b = true → adjacency a c = true →
      adjacency a d = true → adjacency b c = true → adjacency b d = true →
      adjacency c d = true → False := by decide
  by_contra h
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp h
  have edge (i j : Fin 4) (hne : i ≠ j) : host.Adj (f i) (f j) := f.toHom.map_adj hne
  exact test _ _ _ _ (edge 0 1 (by decide)) (edge 0 2 (by decide))
    (edge 0 3 (by decide)) (edge 1 2 (by decide)) (edge 1 3 (by decide)) (edge 2 3 (by decide))

private def endpoints : Fin 29 → Fin 11 × Fin 11 := ![(0, 4), (0, 6), (0, 8), (0, 10), (1, 5), (1, 7), (1, 8), (1, 10), (2, 6), (2, 8), (2, 9), (2, 10), (3, 7), (3, 8), (3, 9), (3, 10), (4, 6), (4, 9), (4, 10), (5, 7), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 10), (9, 10)]
private def face : Fin 22 → Fin 29 × Fin 29 × Fin 29 := ![(0, 16, 1), (0, 18, 3), (1, 23, 2), (2, 27, 3), (4, 19, 5), (4, 21, 7), (5, 25, 6), (6, 27, 7), (8, 23, 9), (8, 24, 10), (9, 27, 11), (10, 28, 11), (12, 25, 13), (12, 26, 14), (13, 27, 15), (14, 28, 15), (16, 24, 17), (17, 28, 18), (19, 26, 20), (20, 28, 21), (22, 25, 23), (22, 26, 24)]
def Triangle (a b c : Fin 29) : Prop := ∃ i, face i = (a,b,c)

theorem realized : Realizable Triangle := by
  have edge : ∀ i, adjacency (endpoints i).1 (endpoints i).2 = true := by decide
  let label (i : Fin 29) : host.edgeSet := ⟨s((endpoints i).1,(endpoints i).2),edge i⟩
  refine ⟨11,host,free,label,?_⟩
  rintro a b c ⟨i,hi⟩
  have ha : (face i).1 = a := congrArg Prod.fst hi
  have hb : (face i).2.1 = b := congrArg (fun t => t.2.1) hi
  have hc : (face i).2.2 = c := congrArg (fun t => t.2.2) hi
  subst a
  subst b
  subst c
  have cycle : ∀ t, (endpoints (face t).2.1).1 = (endpoints (face t).1).2 ∧
       (endpoints (face t).2.2).1 = (endpoints (face t).1).1 ∧
       (endpoints (face t).2.2).2 = (endpoints (face t).2.1).2 := by decide
  obtain ⟨ab,ca,bc⟩ := cycle i
  refine ⟨(endpoints (face i).1).1,(endpoints (face i).1).2,(endpoints (face i).2.1).2,rfl,?_,?_⟩
  · change s(_,_) = s(_,_)
    rw [ab]
  · change s(_,_) = s(_,_)
    rw [ca,bc]
    exact Sym2.eq_swap

private def side (t : Fin 29 × Fin 29 × Fin 29) (x y : Fin 29) : Bool :=
  ((t.1 == x && t.2.1 == y) || (t.2.1 == x && t.2.2 == y) || (t.2.2 == x && t.1 == y))
private def conflictRows : Fin 29 → ℕ := ![327690, 8454149, 142606346, 134479877, 2621600, 34078800, 167772320, 136314960, 25167360, 142608640, 285214976, 402654720, 100687872, 167809024, 335581184, 402677760, 16908291, 285540352, 268566537, 68157488, 338165760, 269484176, 125829120, 37749510, 71501056, 12595296, 22564864, 43724, 3591168]
private def conflict (x y : Fin 29) : Bool := (conflictRows x).testBit y.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem witnessed : ∀ x y : Fin 29, conflict x y = true →
    ∃ i : Fin 22, side (face i) x y = true ∨ side (face i) y x = true := by decide

/-- The children of a split test colours 0, 1 and 2. Each leaf names two
already equally coloured labels occurring together in a required triangle. -/
private def refutation : Tree 29 :=
  (.split 27
    (.split 2
      (.clash 2 27)
      (.split 3
        (.clash 3 27)
        (.clash 3 2)
        (.split 23
          (.split 1
            (.clash 1 23)
            (.clash 1 2)
            (.split 25
              (.clash 25 23)
              (.split 6
                (.clash 6 27)
                (.clash 6 25)
                (.split 5
                  (.split 7
                    (.clash 7 27)
                    (.split 4
                      (.clash 4 5)
                      (.clash 4 7)
                      (.split 13
                        (.clash 13 27)
                        (.clash 13 25)
                        (.split 12
                          (.split 15
                            (.clash 15 27)
                            (.split 14
                              (.clash 14 12)
                              (.clash 14 15)
                              (.split 28
                                (.split 21 (.clash 21 28) (.clash 21 7) (.clash 21 4))
                                (.clash 28 15)
                                (.clash 28 14)))
                            (.clash 15 13))
                          (.clash 12 25)
                          (.clash 12 13))))
                    (.clash 7 6))
                  (.clash 5 25)
                  (.clash 5 6)))
              (.split 6
                (.clash 6 27)
                (.split 5
                  (.split 7
                    (.clash 7 27)
                    (.clash 7 6)
                    (.split 4
                      (.clash 4 5)
                      (.split 13
                        (.clash 13 27)
                        (.split 12
                          (.split 15
                            (.clash 15 27)
                            (.clash 15 13)
                            (.split 14
                              (.clash 14 12)
                              (.split 28
                                (.split 21 (.clash 21 28) (.clash 21 4) (.clash 21 7))
                                (.clash 28 14)
                                (.clash 28 15))
                              (.clash 14 15)))
                          (.clash 12 13)
                          (.clash 12 25))
                        (.clash 13 25))
                      (.clash 4 7)))
                  (.clash 5 6)
                  (.clash 5 25))
                (.clash 6 25))))
          (.clash 23 2)
          (.split 1
            (.split 0
              (.clash 0 1)
              (.split 9
                (.clash 9 27)
                (.split 8
                  (.split 11
                    (.clash 11 27)
                    (.clash 11 9)
                    (.split 10
                      (.clash 10 8)
                      (.split 28
                        (.split 18 (.clash 18 28) (.clash 18 0) (.clash 18 3))
                        (.clash 28 10)
                        (.clash 28 11))
                      (.clash 10 11)))
                  (.clash 8 9)
                  (.clash 8 23))
                (.clash 9 23))
              (.clash 0 3))
            (.clash 1 2)
            (.clash 1 23))))
      (.split 3
        (.clash 3 27)
        (.split 23
          (.split 1
            (.clash 1 23)
            (.split 25
              (.clash 25 23)
              (.split 6
                (.clash 6 27)
                (.clash 6 25)
                (.split 5
                  (.split 7
                    (.clash 7 27)
                    (.split 4
                      (.clash 4 5)
                      (.clash 4 7)
                      (.split 13
                        (.clash 13 27)
                        (.clash 13 25)
                        (.split 12
                          (.split 15
                            (.clash 15 27)
                            (.split 14
                              (.clash 14 12)
                              (.clash 14 15)
                              (.split 28
                                (.split 21 (.clash 21 28) (.clash 21 7) (.clash 21 4))
                                (.clash 28 15)
                                (.clash 28 14)))
                            (.clash 15 13))
                          (.clash 12 25)
                          (.clash 12 13))))
                    (.clash 7 6))
                  (.clash 5 25)
                  (.clash 5 6)))
              (.split 6
                (.clash 6 27)
                (.split 5
                  (.split 7
                    (.clash 7 27)
                    (.clash 7 6)
                    (.split 4
                      (.clash 4 5)
                      (.split 13
                        (.clash 13 27)
                        (.split 12
                          (.split 15
                            (.clash 15 27)
                            (.clash 15 13)
                            (.split 14
                              (.clash 14 12)
                              (.split 28
                                (.split 21 (.clash 21 28) (.clash 21 4) (.clash 21 7))
                                (.clash 28 14)
                                (.clash 28 15))
                              (.clash 14 15)))
                          (.clash 12 13)
                          (.clash 12 25))
                        (.clash 13 25))
                      (.clash 4 7)))
                  (.clash 5 6)
                  (.clash 5 25))
                (.clash 6 25)))
            (.clash 1 2))
          (.split 1
            (.split 0
              (.clash 0 1)
              (.clash 0 3)
              (.split 9
                (.clash 9 27)
                (.clash 9 23)
                (.split 8
                  (.split 11
                    (.clash 11 27)
                    (.split 10
                      (.clash 10 8)
                      (.clash 10 11)
                      (.split 28
                        (.split 18 (.clash 18 28) (.clash 18 3) (.clash 18 0))
                        (.clash 28 11)
                        (.clash 28 10)))
                    (.clash 11 9))
                  (.clash 8 23)
                  (.clash 8 9))))
            (.clash 1 23)
            (.clash 1 2))
          (.clash 23 2))
        (.clash 3 2)))
    (.split 2
      (.split 3
        (.clash 3 2)
        (.clash 3 27)
        (.split 23
          (.clash 23 2)
          (.split 1
            (.clash 1 2)
            (.clash 1 23)
            (.split 25
              (.split 6
                (.clash 6 25)
                (.clash 6 27)
                (.split 5
                  (.clash 5 25)
                  (.split 7
                    (.split 4
                      (.clash 4 7)
                      (.clash 4 5)
                      (.split 13
                        (.clash 13 25)
                        (.clash 13 27)
                        (.split 12
                          (.clash 12 25)
                          (.split 15
                            (.split 14
                              (.clash 14 15)
                              (.clash 14 12)
                              (.split 28
                                (.clash 28 15)
                                (.split 21 (.clash 21 7) (.clash 21 28) (.clash 21 4))
                                (.clash 28 14)))
                            (.clash 15 27)
                            (.clash 15 13))
                          (.clash 12 13))))
                    (.clash 7 27)
                    (.clash 7 6))
                  (.clash 5 6)))
              (.clash 25 23)
              (.split 6
                (.split 5
                  (.clash 5 6)
                  (.split 7
                    (.clash 7 6)
                    (.clash 7 27)
                    (.split 4
                      (.split 13
                        (.split 12
                          (.clash 12 13)
                          (.split 15
                            (.clash 15 13)
                            (.clash 15 27)
                            (.split 14
                              (.split 28
                                (.clash 28 14)
                                (.split 21 (.clash 21 4) (.clash 21 28) (.clash 21 7))
                                (.clash 28 15))
                              (.clash 14 12)
                              (.clash 14 15)))
                          (.clash 12 25))
                        (.clash 13 27)
                        (.clash 13 25))
                      (.clash 4 5)
                      (.clash 4 7)))
                  (.clash 5 25))
                (.clash 6 27)
                (.clash 6 25))))
          (.split 1
            (.clash 1 2)
            (.split 0
              (.split 9
                (.split 8
                  (.clash 8 9)
                  (.split 11
                    (.clash 11 9)
                    (.clash 11 27)
                    (.split 10
                      (.split 28
                        (.clash 28 10)
                        (.split 18 (.clash 18 0) (.clash 18 28) (.clash 18 3))
                        (.clash 28 11))
                      (.clash 10 8)
                      (.clash 10 11)))
                  (.clash 8 23))
                (.clash 9 27)
                (.clash 9 23))
              (.clash 0 1)
              (.clash 0 3))
            (.clash 1 23))))
      (.clash 2 27)
      (.split 3
        (.split 23
          (.split 1
            (.clash 1 23)
            (.split 0
              (.clash 0 3)
              (.clash 0 1)
              (.split 9
                (.clash 9 23)
                (.clash 9 27)
                (.split 8
                  (.clash 8 23)
                  (.split 11
                    (.split 10
                      (.clash 10 11)
                      (.clash 10 8)
                      (.split 28
                        (.clash 28 11)
                        (.split 18 (.clash 18 3) (.clash 18 28) (.clash 18 0))
                        (.clash 28 10)))
                    (.clash 11 27)
                    (.clash 11 9))
                  (.clash 8 9))))
            (.clash 1 2))
          (.split 1
            (.split 25
              (.split 6
                (.clash 6 25)
                (.clash 6 27)
                (.split 5
                  (.clash 5 25)
                  (.split 7
                    (.split 4
                      (.clash 4 7)
                      (.clash 4 5)
                      (.split 13
                        (.clash 13 25)
                        (.clash 13 27)
                        (.split 12
                          (.clash 12 25)
                          (.split 15
                            (.split 14
                              (.clash 14 15)
                              (.clash 14 12)
                              (.split 28
                                (.clash 28 15)
                                (.split 21 (.clash 21 7) (.clash 21 28) (.clash 21 4))
                                (.clash 28 14)))
                            (.clash 15 27)
                            (.clash 15 13))
                          (.clash 12 13))))
                    (.clash 7 27)
                    (.clash 7 6))
                  (.clash 5 6)))
              (.clash 25 23)
              (.split 6
                (.split 5
                  (.clash 5 6)
                  (.split 7
                    (.clash 7 6)
                    (.clash 7 27)
                    (.split 4
                      (.split 13
                        (.split 12
                          (.clash 12 13)
                          (.split 15
                            (.clash 15 13)
                            (.clash 15 27)
                            (.split 14
                              (.split 28
                                (.clash 28 14)
                                (.split 21 (.clash 21 4) (.clash 21 28) (.clash 21 7))
                                (.clash 28 15))
                              (.clash 14 12)
                              (.clash 14 15)))
                          (.clash 12 25))
                        (.clash 13 27)
                        (.clash 13 25))
                      (.clash 4 5)
                      (.clash 4 7)))
                  (.clash 5 25))
                (.clash 6 27)
                (.clash 6 25)))
            (.clash 1 23)
            (.clash 1 2))
          (.clash 23 2))
        (.clash 3 27)
        (.clash 3 2)))
    (.split 2
      (.split 3
        (.clash 3 2)
        (.split 23
          (.clash 23 2)
          (.split 1
            (.clash 1 2)
            (.clash 1 23)
            (.split 0
              (.split 9
                (.split 8
                  (.clash 8 9)
                  (.clash 8 23)
                  (.split 11
                    (.clash 11 9)
                    (.split 10
                      (.split 28
                        (.clash 28 10)
                        (.clash 28 11)
                        (.split 18 (.clash 18 0) (.clash 18 3) (.clash 18 28)))
                      (.clash 10 11)
                      (.clash 10 8))
                    (.clash 11 27)))
                (.clash 9 23)
                (.clash 9 27))
              (.clash 0 3)
              (.clash 0 1)))
          (.split 1
            (.clash 1 2)
            (.split 25
              (.split 6
                (.clash 6 25)
                (.split 5
                  (.clash 5 25)
                  (.clash 5 6)
                  (.split 7
                    (.split 4
                      (.clash 4 7)
                      (.split 13
                        (.clash 13 25)
                        (.split 12
                          (.clash 12 25)
                          (.clash 12 13)
                          (.split 15
                            (.split 14
                              (.clash 14 15)
                              (.split 28
                                (.clash 28 15)
                                (.clash 28 14)
                                (.split 21 (.clash 21 7) (.clash 21 4) (.clash 21 28)))
                              (.clash 14 12))
                            (.clash 15 13)
                            (.clash 15 27)))
                        (.clash 13 27))
                      (.clash 4 5))
                    (.clash 7 6)
                    (.clash 7 27)))
                (.clash 6 27))
              (.split 6
                (.split 5
                  (.clash 5 6)
                  (.clash 5 25)
                  (.split 7
                    (.clash 7 6)
                    (.split 4
                      (.split 13
                        (.split 12
                          (.clash 12 13)
                          (.clash 12 25)
                          (.split 15
                            (.clash 15 13)
                            (.split 14
                              (.split 28
                                (.clash 28 14)
                                (.clash 28 15)
                                (.split 21 (.clash 21 4) (.clash 21 7) (.clash 21 28)))
                              (.clash 14 15)
                              (.clash 14 12))
                            (.clash 15 27)))
                        (.clash 13 25)
                        (.clash 13 27))
                      (.clash 4 7)
                      (.clash 4 5))
                    (.clash 7 27)))
                (.clash 6 25)
                (.clash 6 27))
              (.clash 25 23))
            (.clash 1 23)))
        (.clash 3 27))
      (.split 3
        (.split 23
          (.split 1
            (.clash 1 23)
            (.clash 1 2)
            (.split 0
              (.clash 0 3)
              (.split 9
                (.clash 9 23)
                (.split 8
                  (.clash 8 23)
                  (.clash 8 9)
                  (.split 11
                    (.split 10
                      (.clash 10 11)
                      (.split 28
                        (.clash 28 11)
                        (.clash 28 10)
                        (.split 18 (.clash 18 3) (.clash 18 0) (.clash 18 28)))
                      (.clash 10 8))
                    (.clash 11 9)
                    (.clash 11 27)))
                (.clash 9 27))
              (.clash 0 1)))
          (.clash 23 2)
          (.split 1
            (.split 25
              (.split 6
                (.clash 6 25)
                (.split 5
                  (.clash 5 25)
                  (.clash 5 6)
                  (.split 7
                    (.split 4
                      (.clash 4 7)
                      (.split 13
                        (.clash 13 25)
                        (.split 12
                          (.clash 12 25)
                          (.clash 12 13)
                          (.split 15
                            (.split 14
                              (.clash 14 15)
                              (.split 28
                                (.clash 28 15)
                                (.clash 28 14)
                                (.split 21 (.clash 21 7) (.clash 21 4) (.clash 21 28)))
                              (.clash 14 12))
                            (.clash 15 13)
                            (.clash 15 27)))
                        (.clash 13 27))
                      (.clash 4 5))
                    (.clash 7 6)
                    (.clash 7 27)))
                (.clash 6 27))
              (.split 6
                (.split 5
                  (.clash 5 6)
                  (.clash 5 25)
                  (.split 7
                    (.clash 7 6)
                    (.split 4
                      (.split 13
                        (.split 12
                          (.clash 12 13)
                          (.clash 12 25)
                          (.split 15
                            (.clash 15 13)
                            (.split 14
                              (.split 28
                                (.clash 28 14)
                                (.clash 28 15)
                                (.split 21 (.clash 21 4) (.clash 21 7) (.clash 21 28)))
                              (.clash 14 15)
                              (.clash 14 12))
                            (.clash 15 27)))
                        (.clash 13 25)
                        (.clash 13 27))
                      (.clash 4 7)
                      (.clash 4 5))
                    (.clash 7 27)))
                (.clash 6 25)
                (.clash 6 27))
              (.clash 25 23))
            (.clash 1 2)
            (.clash 1 23)))
        (.clash 3 2)
        (.clash 3 27))
      (.clash 2 27)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked : valid conflict (fun _ => none) refutation = true := by rfl

theorem does_not_fold :
    ¬ ∃ f : Fin 29 → Fin 3, ∀ a b c, Triangle a b c →
      f a ≠ f b ∧ f b ≠ f c ∧ f c ≠ f a := by
  rintro ⟨f,fold⟩
  apply sound conflict refutation _ checked f _ (by simp)
  have forward (i : Fin 22) (x y) (h : side (face i) x y = true) : f x ≠ f y := by
    have diff := fold _ _ _ ⟨i,rfl⟩
    simp [side] at h
    rcases h with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩)
    · exact diff.1
    · exact diff.2.1
    · exact diff.2.2
  intro x y xy
  obtain ⟨i,h | h⟩ := witnessed x y xy
  · exact forward i x y h
  · exact (forward i y x h).symm

end W868.SmallestNonfold

#print axioms W868.SmallestNonfold.realized
#print axioms W868.SmallestNonfold.does_not_fold
