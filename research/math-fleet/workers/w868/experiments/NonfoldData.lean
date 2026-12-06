prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Vector.Basic
import W868Draft.FoldRefutation

/-!
A finite certificate for the 11-vertex graph on line 524 of Olivier Lalonde's
edge-5-critical census (graph6 J?`DQnrNvx_). Its 29 edges are listed in
lexicographic order. The source contains all data used by the kernel.
-/
namespace W868.SmallestNonfold.Data

open W868.FoldCertificate

private def rows : Vector Nat 11 := ⟨#[1360, 1440, 1856, 1920, 1601, 1666, 917, 874, 1231, 1276, 831], rfl⟩

def adjacency (x y : Fin 11) : Bool := (rows.get x).testBit y.val

theorem adjacency_symm : ∀ x y, adjacency x y = adjacency y x := by decide

theorem adjacency_diag : ∀ x, adjacency x x = false := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem triangleCommon : ∀ a b c : Fin 11,
    adjacency a b = true → adjacency a c = true → adjacency b c = true →
    ((rows.get a &&& rows.get b) &&& rows.get c) = 0 := by decide

theorem noFour : ∀ a b c d : Fin 11,
    adjacency a b = true → adjacency a c = true → adjacency a d = true →
    adjacency b c = true → adjacency b d = true → adjacency c d = true → False := by
  intro a b c d ab ac ad bc bd cd
  have bit := congrArg (fun n : Nat => n.testBit d.val) (triangleCommon a b c ab ac bc)
  change (rows.get a).testBit d.val = true at ad
  change (rows.get b).testBit d.val = true at bd
  change (rows.get c).testBit d.val = true at cd
  simp [ad, bd, cd] at bit

private def endpointTable : Vector (Fin 11 × Fin 11) 29 := ⟨#[(0, 4), (0, 6), (0, 8), (0, 10), (1, 5), (1, 7), (1, 8), (1, 10), (2, 6), (2, 8), (2, 9), (2, 10), (3, 7), (3, 8), (3, 9), (3, 10), (4, 6), (4, 9), (4, 10), (5, 7), (5, 9), (5, 10), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 10), (9, 10)], rfl⟩
private def faceTable : Vector (Fin 29 × Fin 29 × Fin 29) 22 := ⟨#[(0, 16, 1), (0, 18, 3), (1, 23, 2), (2, 27, 3), (4, 19, 5), (4, 21, 7), (5, 25, 6), (6, 27, 7), (8, 23, 9), (8, 24, 10), (9, 27, 11), (10, 28, 11), (12, 25, 13), (12, 26, 14), (13, 27, 15), (14, 28, 15), (16, 24, 17), (17, 28, 18), (19, 26, 20), (20, 28, 21), (22, 25, 23), (22, 26, 24)], rfl⟩

def endpoints (i : Fin 29) : Fin 11 × Fin 11 := endpointTable.get i
def face (i : Fin 22) : Fin 29 × Fin 29 × Fin 29 := faceTable.get i
def Triangle (a b c : Fin 29) : Prop := ∃ i, face i = (a,b,c)

theorem listedEdges : ∀ i, adjacency (endpoints i).1 (endpoints i).2 = true := by decide

/-- The second edge starts at the end of the first. The last edge joins
the first and last vertices in the canonical endpoint ordering. -/
theorem triangleIncidences : ∀ t,
    (endpoints (face t).2.1).1 = (endpoints (face t).1).2 ∧
    (endpoints (face t).2.2).1 = (endpoints (face t).1).1 ∧
    (endpoints (face t).2.2).2 = (endpoints (face t).2.1).2 := by decide

private def side (t : Fin 29 × Fin 29 × Fin 29) (x y : Fin 29) : Bool :=
  ((t.1 == x && t.2.1 == y) || (t.2.1 == x && t.2.2 == y) || (t.2.2 == x && t.1 == y))
/-- For each ordered pair of labels choose a candidate face, stored as a
five-bit index in the row of the first label. The conflict test checks the
actual edges of that face, so soundness is independent of the lookup data. -/
private def faceIndexRows : Vector Nat 29 := ⟨#[1237940039285380274899156992, 83076749736557242056487941267523584, 130668511974390106527177905741740260819008, 130668428897641607909975134634073892326401, 202982552361545232914831533670400, 255211775349160172626059630767360704512, 305148212536351567110781179214678863118336, 304893000963984959299700352498344351760384, 12295358961010471824370629881731481600, 435561761965800179462088083761194663411712, 15331774287041765474048662843035953871716352, 15767323753648604643038925822695154542182400, 18205106630270207811080954424694975496192, 610296425072703134750481239568331833344000, 20924643306702347995856530326118208173506560, 21516734625144780921734328560270392583782400, 21267647933177623986103603101935075328, 23694563041086740710859148090900588666028032, 23694541773438787745537346535047155140296705, 24500330441125280173471100962028107333632, 26506635254444867168344420275653354043998208, 26482134923279200341978001807398538453188608, 29463169294070025895333448370526512742400, 850731878786638832796579461332136364096, 28583746080917976551601283476573269262336, 856728981658247015264447725276495872, 27941071000754823275217047540404846592, 529421915555526076369920, 794838629563806817518162014109696], rfl⟩

private def faceIndex (x y : Fin 29) : Fin 22 :=
  let field := ((faceIndexRows.get x) >>> (5 * y.val)) &&& 31
  ⟨field % 22, Nat.mod_lt _ (by decide)⟩

private def conflict (x y : Fin 29) : Bool :=
  let t := face (faceIndex x y)
  side t x y || side t y x

private theorem witnessed (x y : Fin 29) (h : conflict x y = true) :
    ∃ i : Fin 22, side (face i) x y = true ∨ side (face i) y x = true :=
by
  refine ⟨faceIndex x y, ?_⟩
  change (side (face (faceIndex x y)) x y || side (face (faceIndex x y)) y x) = true at h
  cases left : side (face (faceIndex x y)) x y with
  | false => exact Or.inr (by simpa [left] using h)
  | true => exact Or.inl rfl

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

theorem noThreeColoring :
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

end W868.SmallestNonfold.Data

#print axioms W868.SmallestNonfold.Data.adjacency_symm
#print axioms W868.SmallestNonfold.Data.adjacency_diag
#print axioms W868.SmallestNonfold.Data.noFour
#print axioms W868.SmallestNonfold.Data.listedEdges
#print axioms W868.SmallestNonfold.Data.triangleIncidences
#print axioms W868.SmallestNonfold.Data.noThreeColoring
