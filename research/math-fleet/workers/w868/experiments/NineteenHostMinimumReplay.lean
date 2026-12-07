import Mathlib
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace W868.FoldCertificate

/-- A finite refutation of a three-colouring. A leaf tests an edge of the
conflict graph. An internal node exhausts the three colours of one label. -/
inductive Tree (n : Nat) where
  | clash (x y : Fin n)
  | split (x : Fin n) (zero one two : Tree n)

def mark {n : Nat} (s : Fin n → Option (Fin 3)) (x : Fin n) (a : Fin 3) (y : Fin n) :
    Option (Fin 3) := if y = x then some a else s y

def valid {n : Nat} (adj : Fin n → Fin n → Bool) (s : Fin n → Option (Fin 3)) :
    Tree n → Bool
  | .clash x y => adj x y && (s x).isSome && (s x == s y)
  | .split x l m r => valid adj (mark s x 0) l && valid adj (mark s x 1) m &&
      valid adj (mark s x 2) r

theorem sound {n : Nat} (adj : Fin n → Fin n → Bool) (t : Tree n)
    (s : Fin n → Option (Fin 3)) (ok : valid adj s t = true) (c : Fin n → Fin 3)
    (proper : ∀ x y, adj x y = true → c x ≠ c y)
    (consistent : ∀ x a, s x = some a → c x = a) : False := by
  induction t generalizing s with
  | clash x y =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨edge, present⟩, equal⟩ := ok
    cases h : s x with
    | none => simp [h] at present
    | some a =>
      exact proper x y edge ((consistent x a h).trans (consistent y a (equal ▸ h)).symm)
  | split x l m r il im ir =>
    simp only [valid, Bool.and_eq_true] at ok
    have keep : ∀ y a, mark s x (c x) y = some a → c y = a := by
      intro y a h
      by_cases eq : y = x
      · subst y
        simpa [mark] using h
      · exact consistent y a (by simpa [mark, eq] using h)
    have values : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases values (c x) with e | e | e
    · rw [e] at keep
      exact il _ ok.1.1 keep
    · rw [e] at keep
      exact im _ ok.1.2 keep
    · rw [e] at keep
      exact ir _ ok.2 keep

end W868.FoldCertificate

#print axioms W868.FoldCertificate.sound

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

namespace W868.SmallestNonfold.Nineteen

open W868.SmallestNonfold.Data (face)

def chosen (i : Fin 19) : Fin 22 :=
  (⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20], rfl⟩ : Vector (Fin 22) 19).get i

def Triangle (a b c : Fin 29) : Prop := ∃ i, face (chosen i) = (a,b,c)

private def mark (q x : Fin 3) : Nat := if q = x then 1 else 0

private theorem count_once : ∀ a b c q : Fin 3, a ≠ b ∧ b ≠ c ∧ c ≠ a →
    mark q a + mark q b + mark q c = 1 := by decide

private theorem absent : ∀ a b c : Fin 3, ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    ∃ q, mark q a = 0 ∧ mark q b = 0 ∧ mark q c = 0 := by decide

theorem noThreeColoring :
    ¬ ∃ f : Fin 29 → Fin 3, ∀ a b c, Triangle a b c →
      f a ≠ f b ∧ f b ≠ f c ∧ f c ≠ f a := by
  rintro ⟨f,h⟩
  apply W868.SmallestNonfold.Data.noThreeColoring
  refine ⟨f,?_⟩
  have counted (q : Fin 3) (j : Fin 19) :
      mark q (f (face (chosen j)).1) + mark q (f (face (chosen j)).2.1) +
        mark q (f (face (chosen j)).2.2) = 1 :=
    count_once _ _ _ q (h _ _ _ ⟨j,rfl⟩)
  have recovered17 : f 17 ≠ f 28 ∧ f 28 ≠ f 18 ∧ f 18 ≠ f 17 := by
    apply Classical.byContradiction
    intro notRainbow
    obtain ⟨q,ha,hb,hc⟩ := absent (f 17) (f 28) (f 18) notRainbow
    have eq0 : mark q (f 0) + mark q (f 16) + mark q (f 1) = 1 := counted q 0
    have eq1 : mark q (f 0) + mark q (f 18) + mark q (f 3) = 1 := counted q 1
    have eq2 : mark q (f 1) + mark q (f 23) + mark q (f 2) = 1 := counted q 2
    have eq3 : mark q (f 2) + mark q (f 27) + mark q (f 3) = 1 := counted q 3
    have eq8 : mark q (f 8) + mark q (f 23) + mark q (f 9) = 1 := counted q 8
    have eq9 : mark q (f 8) + mark q (f 24) + mark q (f 10) = 1 := counted q 9
    have eq10 : mark q (f 9) + mark q (f 27) + mark q (f 11) = 1 := counted q 10
    have eq11 : mark q (f 10) + mark q (f 28) + mark q (f 11) = 1 := counted q 11
    have eq16 : mark q (f 16) + mark q (f 24) + mark q (f 17) = 1 := counted q 16
    omega
  have recovered19 : f 20 ≠ f 28 ∧ f 28 ≠ f 21 ∧ f 21 ≠ f 20 := by
    apply Classical.byContradiction
    intro notRainbow
    obtain ⟨q,ha,hb,hc⟩ := absent (f 20) (f 28) (f 21) notRainbow
    have eq4 : mark q (f 4) + mark q (f 19) + mark q (f 5) = 1 := counted q 4
    have eq5 : mark q (f 4) + mark q (f 21) + mark q (f 7) = 1 := counted q 5
    have eq6 : mark q (f 5) + mark q (f 25) + mark q (f 6) = 1 := counted q 6
    have eq7 : mark q (f 6) + mark q (f 27) + mark q (f 7) = 1 := counted q 7
    have eq12 : mark q (f 12) + mark q (f 25) + mark q (f 13) = 1 := counted q 12
    have eq13 : mark q (f 12) + mark q (f 26) + mark q (f 14) = 1 := counted q 13
    have eq14 : mark q (f 13) + mark q (f 27) + mark q (f 15) = 1 := counted q 14
    have eq15 : mark q (f 14) + mark q (f 28) + mark q (f 15) = 1 := counted q 15
    have eq18 : mark q (f 19) + mark q (f 26) + mark q (f 20) = 1 := counted q 17
    omega
  have recovered21 : f 22 ≠ f 26 ∧ f 26 ≠ f 24 ∧ f 24 ≠ f 22 := by
    apply Classical.byContradiction
    intro notRainbow
    obtain ⟨q,ha,hb,hc⟩ := absent (f 22) (f 26) (f 24) notRainbow
    have eq8 : mark q (f 8) + mark q (f 23) + mark q (f 9) = 1 := counted q 8
    have eq9 : mark q (f 8) + mark q (f 24) + mark q (f 10) = 1 := counted q 9
    have eq10 : mark q (f 9) + mark q (f 27) + mark q (f 11) = 1 := counted q 10
    have eq11 : mark q (f 10) + mark q (f 28) + mark q (f 11) = 1 := counted q 11
    have eq12 : mark q (f 12) + mark q (f 25) + mark q (f 13) = 1 := counted q 12
    have eq13 : mark q (f 12) + mark q (f 26) + mark q (f 14) = 1 := counted q 13
    have eq14 : mark q (f 13) + mark q (f 27) + mark q (f 15) = 1 := counted q 14
    have eq15 : mark q (f 14) + mark q (f 28) + mark q (f 15) = 1 := counted q 15
    have eq20 : mark q (f 22) + mark q (f 25) + mark q (f 23) = 1 := counted q 18
    omega
  have positions : ∀ i : Fin 22, i = 17 ∨ i = 19 ∨ i = 21 ∨ ∃ j, chosen j = i := by decide
  rintro a b c ⟨i,hi⟩
  have good : f (face i).1 ≠ f (face i).2.1 ∧ f (face i).2.1 ≠ f (face i).2.2 ∧
      f (face i).2.2 ≠ f (face i).1 := by
    rcases positions i with p17 | p19 | p21 | ⟨j,hj⟩
    · subst i
      exact recovered17
    · subst i
      exact recovered19
    · subst i
      exact recovered21
    · rw [← hj]
      exact h _ _ _ ⟨j,rfl⟩
  rw [hi] at good
  exact good

/-- The same host certifies each of the nineteen selected faces. -/
theorem triangle_subset {a b c : Fin 29} (t : Triangle a b c) :
    W868.SmallestNonfold.Data.Triangle a b c := by
  obtain ⟨i,e⟩ := t
  exact ⟨chosen i,e⟩

end W868.SmallestNonfold.Nineteen

#print axioms W868.SmallestNonfold.Nineteen.noThreeColoring
#print axioms W868.SmallestNonfold.Nineteen.triangle_subset

namespace W868.NineteenCover

/-- Low twenty bits: four five-bit exceptional face indices (duplicates
pad smaller sets). Remaining bits: two bits per one of the 29 edge colours. -/
def certificates : Array Nat := #[
  416891064659736560672, 413198112979251905024, 763614195809402799648, 413144069783773317184, 413144069783790128224,
  201070740242530457633281, 200720216073309249914401, 100389528331075098576961, 100389528331074981170273, 181078221233443842665834,
  154087460462839460181420, 23729544696702056217036, 154087462098912762379756, 23729545699456660748749, 154087461518370622914029,
  154087459776744204516846, 201070812300124495595056, 11825054615981349523058, 767437751879039730178, 100389600388669137012258,
  101090612698314365308002, 7320998571267511988, 413148573383392772611, 100389672446263124608547, 5950342312095444978244,
  5951495233600051859044, 5946883550674000450724, 5946883547594508933316, 5946883550691180387556, 11835430909522811112005,
  5940542482398931701349, 5946883550689301305541, 5946883547558270180581, 11835430909510731516486, 5942271861578497904230,
  5946883550649841327334, 5950918772830836968007, 5951495233576697974375, 181078221235505426934088, 181078221241965057781096,
  181078221232619208877352, 181078221235642865887561, 181078221239834754002281, 486931045803734225216, 712093016333153391936,
  486931050201780736352, 712093011935106880864, 486931046078612132096, 121806213036263527680, 689899274084895314208,
  712093013034618508576, 120467079802649961976129, 121039036961936774976833, 100463315314585482449249, 40169628900722297460065,
  100463315307369937391873, 120503973290536243746049, 101016825715903561355553, 121039036955133546779937, 20759908011258896077322,
  40815318995431242520074, 80319544490142944875050, 40815300981032733038122, 343109385674541388299, 40520171084342014694923,
  100463387372179520377387, 200775700424841673496107, 9470500670107518915148, 163532193446170936923724, 7121134100036851487340,
  2381474603838661645932, 9470500705291891003981, 152925027355806990521933, 9468194862282677310061, 10662620731800317253229,
  30795225052504025354830, 19007178372162085639758, 7121134029668107309678, 10662621576225247385198, 9470499350693565583951,
  162369760603021257659983, 151731754179095538848367, 162368607681516650813039, 121168164169889346113858, 81039003543861900006722,
  81020556801093860479330, 81039003545167570064738, 80872982847473391915266, 81039003544136777913602, 81020556799994348851490,
  81039003544068058436898, 121020590217863132500291, 100979932234421881197891, 80946769820675820114275, 100979932225625788175715,
  80946769823768196567299, 80983663311915615704323, 101016825715903494246691, 100979932227824811431203, 7127475168311920710020,
  2386950980985275733380, 4766292736119803629988, 10672708794965090293156, 7127475097943176532420, 10672709639390020425156,
  7127476223843083375076, 10672708513490113582564, 4766291926865823814021, 2386950980985812604293, 9473671239429828268453,
  1224805295088667907493, 26090728008531393008069, 1224806033960481772997, 4766292454631405146597, 162373219367535078200805,
  156433655759899571409286, 2390697975863436825990, 157614247345432610623910, 2390697940679064737190, 26090728008505623204294,
  2390697043477576472006, 151726277801946777276902, 163531618304821044106726, 7127475168274876617095, 2390697975854846891399,
  9473671239395468530087, 1228552289961191855527, 26090728008497033269703, 19011213597444852602311, 7127476223806039282151,
  10672708513466759697895, 20759908010709140263432, 40520171086389908788744, 100463387364963975320104, 120504117405724319602216,
  616062758262934229513, 40225023181361685124617, 20759871982049560252969, 40815300977321881294377, 9621821617023444660544,
  9612021784234823364928, 9621821652207816750400, 152631036875525713409344, 19302321770855592966464, 29962523059383440095552,
  9621820297609491332416, 9612020464820870036800, 162185297408254462734688, 1515337821883388768608, 152629883958419153040736,
  152631036879923759920480, 152629883008441106643296, 152631035929945713523040, 162185297672137253404000, 162184144750632646589792,
  9621245156271141038208, 9621245191455513159808, 19306356996121448360064, 9621243836857187805312, 1523696502791251307648,
  1523695693550693297280, 1523696432422507195520, 162185009441761101589632, 9621245159913273303168, 9621245195097645424768,
  1523696430360922890368, 9621243840499320070272, 1523696503890762933376, 1523695694650204923008, 1523696433522018821248,
  9621243840361881117824, 9621245156271677909152, 9621245191456050030752, 19306356996121179924640, 9621243836857724676256,
  1519949507901815925920, 1519948698661257915552, 1519949437533071813792, 162188756436651073842336, 9621245159913810174112,
  9621245195111872503968, 1519949435471487508640, 9621243840499856941216, 1519949509001327551648, 1519948699760769541280,
  1519949438632583439520, 9621243840362417988768, 28510711017365127440576, 31074803958084354353344, 19306356996120374618304,
  151873851750894312859840, 1523696502792325049536, 1523695693551767039168, 1523696432423580937408, 162185009441762175331520,
  1523696500730740744384, 1523695691490182734016, 1523696430361996632256, 162185009435577422422208, 1523696503891836675264,
  1523695694651278664896, 1523696433523092563136, 19306355873106685830336, 28510711017360832473312, 9621245191435380500704,
  19306356996138359793888, 28510708642415716575456, 1523696502774339874016, 1523695693533781863648, 1523696432405595761888,
  162188756436633893973216, 9621245159893140644064, 9621245195077512765664, 1523696430344011456736, 9621243840479187411168,
  1523696503873851499744, 1523695694633293489376, 19306356999024577815776, 9621243840341748458720, 9618074625789563318528,
  9615768782780349657344, 9618074660973935408384, 9615768817964721747200, 162185296540052593654016, 1515337749453060290816,
  9618073306375609990400, 9615767463366396329216, 9618074625652124365088, 1515337822982900396320, 9621821655712510063904,
  1515337013742342354208, 19302321773741810989344, 1515337752614156220704, 9621820301114184645920, 9612020468325563350304,
  43729562264684693369153, 116317823418150232371521, 43729562299869065459009, 49608309034252696663361, 43729562405422181726529,
  49608309931454184929601, 81500351755862124608833, 49608307679654371245377, 87385151860335681548641, 99287336963156667380065,
  87385151842743495505249, 78529669850050337551713, 81500350634360264276321, 49608309925750468360545, 81500351760260171119969,
  125166099342270940167521, 81507558043030961662081, 49613785411413000759425, 49613786308614489057409, 81507557515265380427905,
  81507558047429008174209, 78530534541178792488065, 81507556393763520064641, 81507557519663426940033, 42619010624810094305409,
  49613785410863244943489, 49613786308064733241473, 42619009041513350406273, 81507558049421872997505, 78530534545370680566913,
  81507556395756384887937, 81507557521656291763329, 43725815269794989353121, 43725815304979361474721, 43725815410532477773985,
  81507557515265648863393, 81507558047429276609697, 87391781141395253144737, 81507556393763788500129, 81507557519663695375521,
  42619010624809825869985, 43725815304429605658785, 43725815409982721958049, 42619009041513081970849, 87391781160980303979681,
  78530534545370949002401, 81507556395756653323425, 81507557521656560198817, 43725815269781299144897, 49613785411401458034881,
  43725815410518787565761, 81507557515266454169793, 81507558047430081916097, 87391781141383978855617, 81507556393764593806529,
  81507557519664500681921, 42619010624809020563649, 49613785410851702218945, 43725815409969031749825, 42619009041512276664513,
  81507558049422946739393, 87391781143376843678913, 81507556395757458629825, 81507557521657365505217, 81507558043014050228449,
  116309464719667094792417, 119286488252305589610721, 81507557515248468994273, 81507558047412096740577, 78530534541161881054433,
  81507556393746608631009, 81507557519646515506401, 42619010624813315530977, 99290217694014724284641, 99290219330088026448097,
  42619009041516571631841, 81507558049404961563873, 78530534545353769133281, 119286488252099431179489, 81507557521639380329697,
  42622469389323646611713, 42623622310828253491457, 43729562299319309645057, 49608309033702940849409, 43729562404872425912577,
  99287337026309866502401, 42622467806026902617345, 118181412391728626384129, 87385151862328546373921, 116317823411347004174625,
  78530822775746832446753, 78529669854242225632545, 81500350636353129101601, 78529668112615807236385, 81500351762253035945249,
  116317824466878166842657, 162941897632307537854858, 45536532539204094771594, 87385223913531672970634, 193739421287056518268298,
  152629879450421479162282, 152631032371926086042026, 157057134053610255631786, 78529597796854346139050, 152629878500443432763850,
  152631031421948039643594, 81500422687556255696330, 78529596055227927741898, 157057098587763190088170, 42623674774094292304362,
  81500423813456162538986, 193739420231525355603434, 162941897638011254423947, 2971770411998343971211, 162941933666808273388939,
  2971734383201325008267, 157057098030516953235883, 1515341516242458100139, 157057134059313972200875, 78529597792456299627947,
  157057097924963836969419, 1515342255114271965643, 81500422691954302207435, 78529596050829881230795, 157057098593466906657259,
  118181520481212059730411, 157057134622263925622251, 42623692784094755276267, 9618074622147439440194, 4835467219973423345986,
  9618074657331811530050, 9615768814322597868866, 30721438073391688530242, 24839231782804794227010, 9618073302733486112066,
  4842961737504722107714, 30721437998624897839458, 28506099335743945683298, 24840385438783168394594, 24839232517278561580386,
  24836637705049031129442, 24839231778406747715938, 24836636579149124287842, 24839230652506840874338, 4840078905991582066818,
  4840079715232140142722, 24836349479070925793410, 4840079433757163497602, 28510711021762104405122, 24836350213544693116034,
  24836349474672879283330, 24836348348772972473474, 4840078906266459971714, 4840079715507018047618, 24836349481888424337538,
  4840079434032041402498, 82208642410476403565698, 76316925291574564660354, 76316923655501262562434, 76316924781401169437826,
  4840078905978160294050, 9621245191469748627618, 24836349479071194228898, 4840079433743741724834, 30724320302386951629986,
  24836350213544961551522, 24836349474673147718818, 24836348348773240908962, 4840078906253038198946, 9621245195111880892578,
  24836349481888692773026, 4840079434018619629730, 82208642410476672001186, 76316925291574296224930, 76316923655500994127010,
  76316924781400901002402, 30724320306760033642690, 30724320324352219719874, 24836349479044619118786, 24836348353144712308930,
  28510711021763178147010, 30724320319954173209794, 24836349474646572608706, 24836348348746665798850, 30724320309577532186818,
  30724320327169718264002, 24836349481862117662914, 24836348355962210853058, 82208642410477477307586, 78530534545358013768898,
  78530532803731595404482, 76316924781386405487810, 4840078905960980424930, 9621244399787016890594, 116309464666890587023586,
  4840079433726561855714, 28510711021758883179746, 83315447016669741231330, 78530532799535412358370, 28510708646813767281890,
  4840078906235858329826, 4840079715476416405730, 78530532803658580959458, 4840079434001439760610, 116309464730456102937826,
  78530534545353718801634, 116309464660087358825698, 116309465785987265701090, 9618074625789571707138, 4835467220248301252866,
  9618074660973943796994, 9615768817964730135810, 24836637712264576186626, 24839231785622292773122, 9618073306375618379010,
  4842961737779600014594, 82201436651073147842850, 116317823411360744714530, 76324131050964130542882, 76325283972468737422626,
  76316635425125110987042, 76325282336395435292962, 76316636551025017830690, 76325283462295342136610, 30721438003022961127747,
  116317823418150299480387, 24840385443181231682883, 24839232521676624868675, 24840384704309417818435, 24839231782804811004227,
  24840383578409510976835, 24839230656904904162627, 30721437998624914616675, 172981537266694374404451, 24840385438783185171811,
  24839232517278578357603, 24840384699911371307363, 24839231778406764493155, 24840383574011464465763, 24839230652506857651555,
  116309464737256126687363, 24836350217942756403331, 24836349479070942570627, 24836348353171035760771, 97419998867367108422787,
  24836350213544709893251, 24836349474672896060547, 24836348348772989250691, 4840078906266443194499, 4840079715507001270403,
  24836349481888441114755, 4840079434032024625283, 116309464730452898489475, 97420000417678503617667, 116309464660084154377347,
  97420000980628457104515, 43725815269795123570851, 43725815304979495692451, 43725815410532611991715, 24836348353171304196259,
  43725815264091407002787, 24836350213544978328739, 24836349474673164496035, 24836348348773257686179, 4840078906253021421731,
  4840079715507269705891, 24836349481888709550243, 4840079434018602852515, 116309464730438939845795, 78530534545370881893539,
  116309464660070195733667, 172976927956720574506147, 43725815269781433362627, 49613785411401592252611, 43725815410518921783491,
  24836348353144729086147, 43725815264077716794563, 30724320319954189987011, 24836349474646589385923, 24836348348746682576067,
  43725815269231677546691, 30724320327169735041219, 24836349481862134440131, 24836348355962227630275, 116309464730451824747715,
  78530534545357996991683, 116309464660083080635587, 116309465785982987510979, 116309464737259347912931, 97420000424261883177187,
  78530532803933442091235, 116309465792790510676195, 97419998867353418214627, 97420000415465790156003, 97419998726615929924835,
  172976927955624552541411, 4840078906235841552611, 4840078923828027629795, 97419998734862267130083, 4840079434001422983395,
  116309464730456119715043, 191866392199146626262243, 116309464660087375602915, 116309465785987282478307, 4840367136642595107075,
  4835467220248284475651, 4840367945883153151235, 4835468029488842519811, 30721438076209203853571, 24839231785622309550339,
  4840367664408176442627, 4842961737779583237379, 116316670489842464403747, 116317823411347071283491, 78530822775746765337891,
  78529669854242158523683, 116316670419473720228131, 116317823340978327107875, 116316671545373627071779, 172981539642739002031395,
  162945068166444938178884, 81507630100624999756100, 152630167680797630805316, 78530462487982801204548, 152630166730819584407876,
  81507628446959511583044, 162945069485858891513156, 81507629572859418426692, 2977246789144957956452, 81507630105023046267236,
  1523700197150320768356, 78530462483584754693476, 1523700936022134634852, 81507628451357558094180, 162945069491562608082276,
  81507629577257464937828, 38195881333104652595460, 99290291317296408867076, 26644131122253075592452, 99290289751591850915076,
  38195881473842140952836, 99290291387665153046788, 38195880013690699267332, 193733079163525164219652, 2977246794436357665060,
  2977210765639338733860, 1523700198249832396068, 2977210730454966646052, 1523700937121646262564, 81507628453350422919460,
  162945069489363584826660, 81507629579250329763108, 157060845054887312503109, 81507630100625268191557, 152630167680797362369861,
  157060881048499959412037, 152630166730819315972421, 81507628446959780018501, 157060845582652893838661, 81507629572859686862149,
  2977246789145494827365, 157060881089388048068965, 1519953202260885386597, 157060881054203675981157, 1519953941132699253093,
  81507628451357826529637, 157060845588356610407781, 157060881617153629404517, 38192134338214411907333, 99282797327516732797189,
  26644131122253612463365, 99282795761812174845189, 38192134478951900264709, 99282797397885476976901, 38192133018800458579205,
  118172333134879847398661, 2977246794436894535973, 2977210765639875604773, 1519953203360397014309, 157060881052004652725541,
  1519953942232210880805, 81507628453350691354917, 157060845586157587152165, 81507629579250598198565, 157060845054901002711366,
  81507630100626073497926, 157060845019716630623558, 87391853194579970405702, 162941320239157831285062, 81507628446960585324870,
  162941322490957644971334, 81507629572860492168518, 2980993784023119049062, 81507630105024120009062, 2980993748838746961254,
  87391853198978016916838, 2980992851637258697062, 81507628451358631836006, 162941322496661361540454, 81507629577258538679654,
  38195881333102505111814, 99290291317295335125254, 26644131122227842659590, 99290289751590777173254, 26644130330579470661894,
  99290291387664079304966, 38195880013688551783686, 118179827124657644420358, 2980993789314518757670, 2980957760517499826470,
  2980993754130146669862, 2980957725333127738662, 2980992856928658405670, 2980956828131639474470, 162941322494462338284838,
  87391853482445858454822, 162945068166411115311431, 81507630100608088322375, 152630167680814542239047, 78530462487965889770823,
  152630166730836495841607, 81507628446942600149319, 162945069485825068645703, 81507629572842506992967, 2980993784000838906215,
  81507630105006134833511, 1523700197133409334631, 2980957720019447887207, 1523700936005223201127, 81507628451340646660455,
  162945069491528785214823, 81507629577240553504103, 38195881333124785254663, 99290291317313320300807, 174843505480219050390791,
  99290289751608762348807, 38195881473862273612039, 118179829376479738247431, 38195880013710831926535, 193733079163562208312583,
  1519954012611155603751, 2980957760495219683623, 1523700198232920962343, 2980957725310847595815, 1523700937104734828839,
  81507628453333511485735, 162945069489329761959207, 81507629579233418329383, 42622523432519175061896, 42623676354023781941640,
  42622541446917684544904, 99287409013535160255880, 26644707583005379084712, 174845234862442137895336, 174842965048229943133608,
  174845270891239156860328, 174842929811081296167368, 174845235654090509894088, 174842965839878315132360, 174845271682887528859080,
  42622521849222431064552, 118181520478119683277288, 118179250663907488515560, 193739420231800233510376, 162941897635812231168393,
  2971770417289743679881, 87385223919922584307081, 2971734388492724716937, 157057098028317929980329, 1515341517341969727913,
  157057134057114948945321, 2971734353308352628137, 157057097922764813713865, 1515342256213783593417, 81500422693947167032777,
  2971733456106864362953, 157057098591267883401705, 42623674770795757421033, 81500423819847073875433, 193739420234823890486761]

/-- Thirty-two ten-bit certificate indices per word, indexed by the colex
rank of the four omitted source faces. -/
def selectors : Array Nat := #[
  54274802475583573485798015640427150176385253483775478213900113031760124704881459977558396239872,
  56375024394834997063035453668383176306183537378614173748272630406588434247606765879060609394714,
  41734801053917107197491004993859035630693603705015180919529266553554031677217924349445343837211,
  61720599839626246215042645764350292326133827246801223012920249338871084364561914300230683,
  64726879876383618649732900866403724496000989068679290866928309568477938515948864812821317164035,
  83518554679176468372336265753258619405624697006312842321627792904125741807326028158593710161946,
  8357964578817190909837223354627060664016527858290466595946046890811058707888235077577167904808,
  66806687634516169484155724032130958261992808723404009011788425380804838337877036237572584525832,
  79328345811197003517897390011960222646297031400301133498109133056658057414137215943184935321632,
  58489495629230134904281279069597759926941870877834586518041676039265448426574207061556904106022,
  6257826291474892855746366360907835372551207245468542711702096078689953362305400388439238544416,
  73078735344295581863754905701393526320481153978050056075507734190892120962086601721795051524103,
  6257844206771235355785157301142212434416256995810042501167140805866115684543167397855687113755,
  81430590812234108705757300129041202215003753887543480488431258646187025463572110139083311812615,
  18791674802823255856847698294746792797091242132169965718009163705180818701881309628810578140199,
  54274802475583573485798015640427150176385253483775462883505567253384870086375499475949726999561,
  66814843743363980411604865616474582107162645907918822067843678600495992289460816979506862516250,
  1108512811688620613637081726844186589034787799356404907499037870386497220811142621834386154228762,
  83508353562617029038961793943379929572109671646600124959964652516197502538635311378741049983004,
  1091809100752792911464213930911486620875953960296323637858488959935533890642176853714532588101672,
  565643066488430973519336891574680079434333540670090084393931066461541602943231546920664193597468,
  87694482413175193998622586860782008287547019735172105391819831719557781197515842147811441753487,
  53014707560037099214035060967077684322652289829426941821561075055262897931025789818646832167,
  73078735326822944659263722292646941078043391040410473173463537695841462854260912314459717901315,
  71359971950781969182727865118487250311938794543830201059479684694824152031560490339028462627,
  83518554679214461197017163274019553372267681392889426589250028223576890348874138916956565150723,
  79336503883063112621464404676468709332801110402207285764882683447446588359629239993000567808040,
  400551519637440279358439546241868995666912319220014324800211202739463895249560435647799611136038,
  18791674861165989362078464908489342316659333271952658278686574177893709537354373869906566742304,
  20879638669803617618719664771940880885656935702411073020010179290887298950013888051330365269001,
  20879638669803617618719664771940880885656935702411073020010181894645354113202742424466882570250,
  14607585036853364716426658505417746716397932484123083918301751319174015722346326315013041563658,
  56391336626180534967313809543241504512298343025007494965474249165420727262733770949552511131652,
  14607585054348772195373212730579328858128413662866752043058790250262735046517602457938148982815,
  83518554679214470474869811029545438615317090528042760263392185379582889596837906452140791963652,
  79342626939414339803979596132487257325098313322160571508317006229062634545788216735643546419240,
  870419745564788421555950378614783652578753565349785888711217599744804758362496522384593108637734,
  18791674802823311496814191167716051813652292135308641200465905684217600692784458671475389394433,
  22967602536783979380591631249134968974222629272652180322011200084106167237192820981678002414601,
  22967602536783979380591631249134968974222629272652180322011200084109889524523016666913570827275,
  27143530270744702904335564203523145151354016413134394926013229961251592031728751437929304304651,
  27143530270744702904335564203523145151354016413134394926013236463038960347163565151806947341325,
  40756641654215924963939986439319597636405547591506806755018308569793860154980215751311373325,
  58462972322207616121143646685518274782250511073933010045487444121042162541471545444574523563011,
  1081369281417891991764184985704564601706719290011989036629540767219834503998498139417235117076508,
  655424535251050706705263398511774684784951492506184612142873580234404566539452127676010428660763,
  1064665570482064274769929767395378455294353072140170104384059419428373316758390296509372521015738,
  41734801053917107219228550338685857185399399244285208484283410973798072903431089770892743441435,
  87694476439462653428282163102421680015990736989724422367528368992699858812529490833305680218274,
  25055566403764341142463597726322462181194496354380409094382298009306515738895630702890981566506,
  25055566403764341142463597726329057062788322842893287624012218273574424935843290909360259084300,
  29231494137725064666207520311236210156907622120747782705456370838441528701346792192728761380876,
  29231494137725064666207530680717233239919709983375502228014254652503495758483839394253635598350,
  20879638669803617618719664771940879285002129153133369425426240452177424523637883514725045647374,
  31319458004705426428079497157911321328485403553616609530015272841968031169804105743297745518602,
  31319458004705426428079497157911321328485403553616609530015272841968031169804113636700323855375,
  10431661234827898731979173208345238933643191673381116839430864164758409974254830557612416711695,
  53006734807028339989703829266031155457896334589398250161444889085052458814526863310609974272,
  10431705034231234942267453127503089986928558457720677617071735440051332332243200164209041085441,
  2138931574573542092328592214197234392374599969721890735303970446610798805882015878632873941010,
  10431705034231234942267453127503090001071986774947468072049536933437842673314567763848801044485,
  85606518546158743945846837390275933047428461195899650187775315295747459472315288654961310717970,
  37556834353026037157151794163448084738644442827497957612713666550405398427320216611216002383910,
  10431697051797175616314061024747195190789461733334123432431772521303661372634381808823608318998,
  45927023072111288701153912008819629026769048336883267617667765179562825224149312650461186119698,
  37556834294687107226754149851066482117383873736259704855686974649244385843078684070656700157507,
  10432993310418450048322840685457342921989886196185844906834017079800721441330196506814187574273,
  20879628705853031594534462253450110634970265919890767572842877000616012416305648408882224060434,
  37556834345245864776998008705875742149883213949092574142862767708674633070574043203631786764298,
  2169520181559299037314292388388931225013664735625314938460211714859702505175780088736846475286,
  27143530270744702904335550379807197343731111912701262060719225921786418532935772692479289083909,
  2157284810748980584520083706565978772003596891282195239493339625977108053632549078918831813645,
  1254799945969631419474917628652388787578571348370945836052807807379125196511023222701705949890565,
  10431681154962310019449770936271111842428454652630714104259675584748769313642815601082604611193,
  48014986937859239892645296879194917627266291163083400304029112887650910154651867457456952065039,
  12519674876885779359119379421155288672577154664267588050505318724835775533406148233513662416896,
  73072610287990604037842481806554265733211209729493500373215724701658039174776193721364338727955,
  48014986937889642310666048614730287844830997191159558315889681301731321214585174248499479316480,
  73072610287990604037842481806554265733211209729493500373215724701658039174776193721374016053288,
  54280935469610868158989799260678788040534835080047292965021099572408152446511644102099601463298,
  12519700774648482553498556652507041945553449880089806681377946332603878666769624740664823519234,
  39644798210281660509054181921919551877910091282842318187444157604783810861400930779014072640521,
  4255445015492109136759531994935719637029832350583224088854440869449100810224496812554522226711,
  4235051550426370085417486892775533616462892490427008121233157748954701446729033953932911594502,
  80598603927095755872774194176155374688444615135071596329164028179476732227205553312025644387334,
  12519660918777537378184260654876504895025572006080207910727441946837185814128631143729593321513,
  48014986939099246431323919394024879121672022160960302638892308897746051617015107830409909525523,
  22967602536774477015016779016765784429880719974159550664580617997781139518113956581169294844488,
  39644798194725100744345265465650573587778706123626072886514687349672271598612380277722353511435,
  84827546368616475718813621161361514236955148243874788112119173655626555552455079290610374436887,
  25055566403764341142463597716202617243340108149201651644961462768535489269958156578981470541826,
  2096112008965815017160638981464410723141403511501038925601584848953155768267215329009617340428,
  33407421871685788170023195591470012563664204713363664711872693753607922836134452971802901626885,
  10431679169558500148903684364833067327710443942334315709387948466393044384911228171121418310657,
  33407421871685788189932002425734066724629988048014930531864366216463240000983334189737646768144,
  6257814320707406702255887752436616866647187860964075437833404493876339414023085865627696513040,
  50111132799727615430320277308572308704914100019286479713394629702597860347927120276563572035591,
  50129484052453297689419968235399403569957166672535496782033101082223162285221900032930126787608,
  75166699197671569967276576108088938366754775678697540850837663109406994897636767969486164758557,
  50129484052453297689419968235399403569957166672535496782033110180146557491007026344058422321188,
  50102952796050545981152090478856320398993842777436805859569270933656929560343896947216475000861,
  87694482401502082289631247737394685887463482158259270796018801920485951777256232894612545495064,
  68884466321614873664156139307299340788482501820221031434495853959125409226190594918083195854890,
  757669696879177654003668837126203986120697736049413163723695391168278975191146364205338232652833,
  60550952142420996133914461139259218771700627566461337893453137156909065819110131210548430266827,
  294196955524840997424313616777481625688453653364284587568053899876620936815692914857585576805400,
  20879638669803617618719664771940880884136743564656629220348796522659911151480317705595483698413,
  1133568378092365963966158587794639600796187649609668267304147616275630916968234250546326352694272,
  81424467749093086396957196274141086693694610220677424876982665046823679583831708234718118966296,
  16695560792916092664036885987029832408739432672761059729375770258838516776146615349731264570410,
  486093886663796891582550677465422961034775377938712450376398304290455701084438042690367982166036,
  25055566397993298659130053296296705655999838874689428891010532739035554153231186143982059464009,
  31319458004705426428079497157903092197189943836987416155295856023606844314898287668624623677452,
  68894641541412222634017613890527226109943618871457792964002505069109673818649753942468632525839,
  50107046762864027881813927920883382475586005863735773340024772907524058507539413842750907356161,
  2106994093482817426917825111108050980998194623438102671256169316699293715824417679841970652189,
  4184075874005408723113384526243697100072505028906604520964265163188712289277706934156395563013,
  75160574154976679449940531820765704215057056814068435578184501147061803285703689672963244706822,
  12519641095854410834018085847891921940231921473936339521911315376826583502769909332259009206274,
  1445619312956392249784374983269708783876721677746217347911435532259318166861141091819533023337491,
  33407421871685788189951463635087284761277554065989372338753010754002564500063375319328426907333,
  52199086694979071405868174458102987552931434553385875823906297503900441980444517357044744863760,
  8357964578836193835511438036685133538253591176591051959453238875024037663659902406891019461657,
  52199086694979071405868189995457270475163236492091131890542473803879057110873481020053115654152,
  8357964578849490465449840691876944198709198611598443173192287816890675075391835003191577043993,
  77248538021983634542343730156257847837069680452221935019758926869294555280370253117047536898056,
  77254649129905042032304479056390849948093183717023219071111125719130599042605446180529490666537,
  18791674802823255856847698294796202967340209811206793683957679046822021163587896033932718674981,
  1127304486491432474648840736179561420448014805532010995864768421490311609121017273825065775926272,
  81426506776306926988552483309143099723691016212916118124287253875521357663263010811722466359321,
  663776388726785344708349478638817327709390783099515292112201465221896251870488325107974582314026,
  70982606277439507974674597429973803172089296295652040392799411099212673343565188292124998138302,
  70972430188595235426028105784491781763982020498002993881359425595316338932042905243593801243685,
  768109516204358522383601983249565955015217281977898668236581841867355064727318549681675832428578,
  27143526288269675857441944910374194204378136531858546344822068323910619016564324412220380308944,
  62628738794479234503224553827928864189198885282660467866785405368397515480615165612075061883917,
  77248538022796224887747345768869540237372492705838437298718990229685635925088077207517201994789,
  29231494137725064666203993532341215516452469911741561370610096084764733988467445026187265483814,
  10431705034231234942267453127503089958657070239412810633269498735643722800028936147877840828430,
  77248538021953243227663483027012187192259267627771198063933257112002013569968479587191577663506,
  1461540794114319106588700276844777734447640120056880202237780698212287533170323032330491577500712,
  37556834310248089892240977387363103979570633914049450474443016598636070933860453764646277837132,
  52195010629844358119257747932169623920284895100124647186494542992604793460457420860304400606230,
  70982605408392584395907269562161232862061510437999566588356617115224500852981792784224111036446,
  62628716883063620539699861406837547113467379475264219861252307465406478988567285928457367754789,
  723185826844735944815044896315534189378516475945977976103851782691187439957272377395934201418786,
  35495385738666149951807506041167833927029023267115704268898961797190177191248095041668027265386,
  35495385738666149951823430112299497505616790694098824134017309220897101992444662121593700369425,
  35495385738666149951823430112286333469158221045761584380556850416857240105519593482686911497233,
  35495385730884091557380128697346731156212421011435579168660155648734893093273986804818583241745,
  35495363827303714537825239211688650443147042674392086448580825161609756878839857851244919931921,
  54287060529799203185463728206094936639129878908212928862153348760350920110410508515807322981393,
  73060396046813110713157901876776478402064044534196487584822332525091489010658973148289239613466,
  66806821031812264727061692002355567798201221369747903297658461493404862648969605700224566725667,
  83518554669485926784162300990821125286483140694471255964744028227628106436470878141526072885283,
  66806813066862210640518526381649041661818088991246459395991037983372947478619450367956240867368,
  194164263676397020678862581639101909547142139947212261062764359282516176599837982482601561069603,
  18852851592951236713180470002351823427826230908804470594372998545543634565132074806508577141786,
  256819372437122092318501323495579639645243602459001623447669155442956728898289542535418259448841,
  85600570704170187839754241665871732282874107514488855088349213755603210035450219151140239567995,
  64718902978912039525455491137854934823025218737356877471049541317483003316729875414437476750381,
  260979155209358780081167285248099833928615021999055176733811914294620346076909592860933932315773,
  214891015137605132415874756270470116749074619799738556895403603047362913637900116267027380872230,
  185763519512170040502416840328519301392993220284554429255475765443544732288968472947076633828455,
  22967602536783975731381240929943937691914536992933701404330380016444442172495306872343187528801,
  235939901038880770749999807632349134752523066076012359223561026678937547650159083485234398768139,
  269331010677284025112804318259498486345059814324411913029249514329884619054123033109568747062385,
  25055566403764341142463597726324168799807588961327757856489348819026909277417541416912503745576,
  10431661260084495177472610850004465894092673433583158824964581248098702137037337496571040772108,
  273523266362461871332721514473603053541479680472890465575073055519451574805496643807477703382017,
  2104341789740964268768802557322468839705520495232948486610158207150132645528994598447223932035,
  265155082943184682619975134892026663025105956861568051884206141402036113698238073862867327666181,
  4218739315214530668635438192595988845396221286338718216933601959941502676883060060527543852163,
  286051049554621202482623665095903005971858551397278125464211217412252202747286750094333509127174,
  277678788090777650086983151118961263562374312524330965803749432317137680320150160213524692902025,
  12519648992852829814130197951429478787393965498989431873085763119634662655718989316398251046025,
  14607585017407685873434880432311376972173328889521124792460836800432639812165791602565645884435,
  68894641683358046977114295088428574240779624937965807670891810337185242716743739522554771021828,
  139775381214279593566417537136391846230238860535091926627772300672555932034021598385601952924708,
  75160574155075434479303112690975559791109771994787775613538359060266888276105386687681648462915,
  123344826070404085169429850354705555378865937094676996183305606267737918765781109151469235416139,
  52199096674499526825374447907213013823099899331274706657319610101506731082951100001347414592575,
  62628864226825260818264453289204533141053258224306132491814193642444024993471958004146378930206,
  77248538022042503296653504077672683016780609096949138166298176707482548558802416023472598717474,
  168986415520734091380231514583053111860736384918794531009998548310630638074483366411006200845381,
  12519784393004471951087582741075357063872623660476298872452314733874079995446119650463228970065,
  35495385738666149951823430112299497505616790694098822827412846682373822401341643526204162071571,
  64718723767535809576768205320517071357935744822817415016328055567503118034563997766061217808401,
  100165148950446876037273028262202353143536715750392978022709107838698953567558984744840973024287,
  104496050663141264473135044969470720392452574233451205827352735551308888415396118701548119351352,
  91821449591380821027933398785169391622997706395207522423231909950829915076390472218572551710778,
  85606518540361128583849902489821158142334672732142737342458062226655432005354692678110974922804,
  58597548079422597715427614085563067157424078312594699670072700367377843954738876594327538148393,
  14607585003795710683333193256992996768787306736724708552334110497186386741855454212414122265632,
  242187480414317549281498464811487943915788370049633093713057014353689054447853970245696045981700,
  18416950090274182597313350299459527557579037337303469736052980825454171198041316344836704380,
  212960064276572315118226040616378964385341001797833939100360234698012968496688093784041068698627,
  87688538553625576648519827436211338911319616225613188428484596933921240700662079147537437153390,
  250555664037465065655294361401848750871020281211929195376975686864271785496680445529766280308745,
  233835616973622245308283552915671239001694353836290020847921375336068217765209088146082004761627,
  27143530270744699195366668672362742766628662781965902898198064360236882562569195653919049646200,
  271435302514927388705356270307570818228783746660786579715553785594301046837696392167283638678541,
  96036136950199898996742201438652502197243000005890503312262774068415676433270547371876954435714,
  29231494137725064666207530680713939013787360198454355232035879819817311255696391988620982048822,
  54278896442397020149456721168415903188885846606380316652510085383819460079321039562833093736462,
  10431741070987961078274610249831122556127736263048958694574664949048859504968725085244947960833,
  2216414764282280656811013375545603518034275351688430285200888889647763265601271348621240981522,
  238011401346296354977228926788412704059403230827785304077894462072168025508123804334156347885573,
  12519684831128795766069870824130945528547548854131194949026838676447539501844063810713121065082,
  85600449254253612700237947277596607404250229143953543253956328979434934689387555061817877224467,
  279770830012185702304467930580018397065257414108202648288511728683599781798351072618445955667970,
  29227523602489143348535006464083917772593671011425456220478655004056872272854258413370645477514,
  50121327943597913060170347079305185516832626147035292632659902480067425187332025221045648622607,
  108557800892533997507003863241146440137990402129742505131163295659634125545644280482947895690273,
  150325242313730595467706802726637280044378403866812544082400612299879434102262998226639343677524,
  60540868515662008238301214809206734250239463509374184562432823208552530573510017306818437521480,
  68894641543356790518406285348723109477368037413204249226478694540833359097456483601024548900897,
  77240379949089992463983425470802106547352799035623840777253246967576383096855822290139155142692,
  79340581936539716109600927578528235533367576874165019754742969027034183183646415681744232551461,
  77248538022051998257026160511549394425223480818568997692237191814783682850595286296422250493993,
  25198298308733618352538771991829227388652022419490725905730148100326690429195588037714500462666,
  154501162075107368513455872122050249020767409785695065122392271532681341582775405594282101324814,
  43847241206587595123087539511108922556471146585449528381690701756378183367262023616312043980878,
  43847241206587596999311296021075849859879564975063253342021381978755243637725759091380453397525,
  43847241206587596999311296000855889859516585129062992026756658973527385320820329730552745710613,
  43847225272817342963881456339649290093377492694026659711753263112698217813568867391760141145109,
  39644798190843585059554688756836443555246538044258662187478608526630450332255795401474865910805,
  43847241206587596999311296021075849859879564975063253335215734640336474368458266942745089168405,
  26083883047465158163964358198182975078367043592825885717]

end W868.NineteenCover

namespace W868.NineteenCover

open W868.SmallestNonfold.Data (face)

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => every n p && p n

theorem every_sound {n : Nat} {p : Nat → Bool} (h : every n p = true) (i : Nat) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have both : every n p = true ∧ p n = true := by
      simpa only [every, Bool.and_eq_true] using h
    by_cases eq : i = n
    · subst i
      exact both.2
    · exact ih both.1 (by omega)

def row (j : Nat) : Nat := certificates[j]?.getD 0

def fault (j : Nat) (k : Fin 4) : Nat := ((row j) >>> (5*k.val)) &&& 31

def hue (j : Nat) (e : Fin 29) : Fin 3 :=
  ⟨(((row j) >>> (20+2*e.val)) &&& 3) % 3, Nat.mod_lt _ (by decide)⟩

def Excused (j i : Nat) : Prop := ∃ k : Fin 4, i = fault j k
instance (j i : Nat) : Decidable (Excused j i) := by unfold Excused; infer_instance

def Rainbow (f : Fin 29 → Fin 3) (i : Fin 22) : Prop :=
  f (face i).1 ≠ f (face i).2.1 ∧ f (face i).2.1 ≠ f (face i).2.2 ∧
    f (face i).2.2 ≠ f (face i).1
instance (f : Fin 29 → Fin 3) (i : Fin 22) : Decidable (Rainbow f i) := by
  unfold Rainbow
  infer_instance

def asFace (i : Nat) : Fin 22 := ⟨i % 22,Nat.mod_lt _ (by decide)⟩

def validRow (j : Nat) : Bool :=
  every 22 fun i => decide (Excused j i ∨ Rainbow (hue j) (asFace i))

def rank (a b c d : Nat) : Nat :=
  a + b*(b-1)/2 + c*(c-1)*(c-2)/6 + d*(d-1)*(d-2)*(d-3)/24

def selected (a b c d : Nat) : Fin 715 :=
  let u := rank a b c d
  let packed := selectors[u/32]?.getD 0
  ⟨((packed >>> (10*(u%32))) &&& 1023) % 715, Nat.mod_lt _ (by decide)⟩

def Fits (j a b c d : Nat) : Prop :=
  ∀ k : Fin 4, fault j k = a ∨ fault j k = b ∨ fault j k = c ∨ fault j k = d
instance (j a b c d : Nat) : Decidable (Fits j a b c d) := by unfold Fits; infer_instance

def validColumn (d : Nat) : Bool :=
  every d fun c => every c fun b => every b fun a => decide (Fits (selected a b c d).val a b c d)

/-- Each proof below reflects at most 32 rows (704 face cells); coverage is
checked by the largest omitted face, visiting only increasing quadruples. -/
theorem rows0 : every 32 (fun i => validRow (0+i)) = true := by decide
theorem rows1 : every 32 (fun i => validRow (32+i)) = true := by decide
theorem rows2 : every 32 (fun i => validRow (64+i)) = true := by decide
theorem rows3 : every 32 (fun i => validRow (96+i)) = true := by decide
theorem rows4 : every 32 (fun i => validRow (128+i)) = true := by decide
theorem rows5 : every 32 (fun i => validRow (160+i)) = true := by decide
theorem rows6 : every 32 (fun i => validRow (192+i)) = true := by decide
theorem rows7 : every 32 (fun i => validRow (224+i)) = true := by decide
theorem rows8 : every 32 (fun i => validRow (256+i)) = true := by decide
theorem rows9 : every 32 (fun i => validRow (288+i)) = true := by decide
theorem rows10 : every 32 (fun i => validRow (320+i)) = true := by decide
theorem rows11 : every 32 (fun i => validRow (352+i)) = true := by decide
theorem rows12 : every 32 (fun i => validRow (384+i)) = true := by decide
theorem rows13 : every 32 (fun i => validRow (416+i)) = true := by decide
theorem rows14 : every 32 (fun i => validRow (448+i)) = true := by decide
theorem rows15 : every 32 (fun i => validRow (480+i)) = true := by decide
theorem rows16 : every 32 (fun i => validRow (512+i)) = true := by decide
theorem rows17 : every 32 (fun i => validRow (544+i)) = true := by decide
theorem rows18 : every 32 (fun i => validRow (576+i)) = true := by decide
theorem rows19 : every 32 (fun i => validRow (608+i)) = true := by decide
theorem rows20 : every 32 (fun i => validRow (640+i)) = true := by decide
theorem rows21 : every 32 (fun i => validRow (672+i)) = true := by decide
theorem rows22 : every 11 (fun i => validRow (704+i)) = true := by decide

theorem column0 : validColumn 0 = true := by decide
theorem column1 : validColumn 1 = true := by decide
theorem column2 : validColumn 2 = true := by decide
theorem column3 : validColumn 3 = true := by decide
theorem column4 : validColumn 4 = true := by decide
theorem column5 : validColumn 5 = true := by decide
theorem column6 : validColumn 6 = true := by decide
theorem column7 : validColumn 7 = true := by decide
theorem column8 : validColumn 8 = true := by decide
theorem column9 : validColumn 9 = true := by decide
theorem column10 : validColumn 10 = true := by decide
theorem column11 : validColumn 11 = true := by decide
theorem column12 : validColumn 12 = true := by decide
theorem column13 : validColumn 13 = true := by decide
theorem column14 : validColumn 14 = true := by decide
theorem column15 : validColumn 15 = true := by decide
theorem column16 : validColumn 16 = true := by decide
theorem column17 : validColumn 17 = true := by decide
theorem column18 : validColumn 18 = true := by decide
theorem column19 : validColumn 19 = true := by decide
theorem column20 : validColumn 20 = true := by decide
theorem column21 : validColumn 21 = true := by decide

theorem all_rows (j : Fin 715) : validRow j.val = true := by
  by_cases h0 : j.val < 32
  · have hspan : j.val-0 < 32 := by omega
    have got := every_sound rows0 (j.val-0) hspan
    have index : 0 + (j.val-0) = j.val := by omega
    exact index ▸ got
  by_cases h1 : j.val < 64
  · have hspan : j.val-32 < 32 := by omega
    have got := every_sound rows1 (j.val-32) hspan
    have index : 32 + (j.val-32) = j.val := by omega
    exact index ▸ got
  by_cases h2 : j.val < 96
  · have hspan : j.val-64 < 32 := by omega
    have got := every_sound rows2 (j.val-64) hspan
    have index : 64 + (j.val-64) = j.val := by omega
    exact index ▸ got
  by_cases h3 : j.val < 128
  · have hspan : j.val-96 < 32 := by omega
    have got := every_sound rows3 (j.val-96) hspan
    have index : 96 + (j.val-96) = j.val := by omega
    exact index ▸ got
  by_cases h4 : j.val < 160
  · have hspan : j.val-128 < 32 := by omega
    have got := every_sound rows4 (j.val-128) hspan
    have index : 128 + (j.val-128) = j.val := by omega
    exact index ▸ got
  by_cases h5 : j.val < 192
  · have hspan : j.val-160 < 32 := by omega
    have got := every_sound rows5 (j.val-160) hspan
    have index : 160 + (j.val-160) = j.val := by omega
    exact index ▸ got
  by_cases h6 : j.val < 224
  · have hspan : j.val-192 < 32 := by omega
    have got := every_sound rows6 (j.val-192) hspan
    have index : 192 + (j.val-192) = j.val := by omega
    exact index ▸ got
  by_cases h7 : j.val < 256
  · have hspan : j.val-224 < 32 := by omega
    have got := every_sound rows7 (j.val-224) hspan
    have index : 224 + (j.val-224) = j.val := by omega
    exact index ▸ got
  by_cases h8 : j.val < 288
  · have hspan : j.val-256 < 32 := by omega
    have got := every_sound rows8 (j.val-256) hspan
    have index : 256 + (j.val-256) = j.val := by omega
    exact index ▸ got
  by_cases h9 : j.val < 320
  · have hspan : j.val-288 < 32 := by omega
    have got := every_sound rows9 (j.val-288) hspan
    have index : 288 + (j.val-288) = j.val := by omega
    exact index ▸ got
  by_cases h10 : j.val < 352
  · have hspan : j.val-320 < 32 := by omega
    have got := every_sound rows10 (j.val-320) hspan
    have index : 320 + (j.val-320) = j.val := by omega
    exact index ▸ got
  by_cases h11 : j.val < 384
  · have hspan : j.val-352 < 32 := by omega
    have got := every_sound rows11 (j.val-352) hspan
    have index : 352 + (j.val-352) = j.val := by omega
    exact index ▸ got
  by_cases h12 : j.val < 416
  · have hspan : j.val-384 < 32 := by omega
    have got := every_sound rows12 (j.val-384) hspan
    have index : 384 + (j.val-384) = j.val := by omega
    exact index ▸ got
  by_cases h13 : j.val < 448
  · have hspan : j.val-416 < 32 := by omega
    have got := every_sound rows13 (j.val-416) hspan
    have index : 416 + (j.val-416) = j.val := by omega
    exact index ▸ got
  by_cases h14 : j.val < 480
  · have hspan : j.val-448 < 32 := by omega
    have got := every_sound rows14 (j.val-448) hspan
    have index : 448 + (j.val-448) = j.val := by omega
    exact index ▸ got
  by_cases h15 : j.val < 512
  · have hspan : j.val-480 < 32 := by omega
    have got := every_sound rows15 (j.val-480) hspan
    have index : 480 + (j.val-480) = j.val := by omega
    exact index ▸ got
  by_cases h16 : j.val < 544
  · have hspan : j.val-512 < 32 := by omega
    have got := every_sound rows16 (j.val-512) hspan
    have index : 512 + (j.val-512) = j.val := by omega
    exact index ▸ got
  by_cases h17 : j.val < 576
  · have hspan : j.val-544 < 32 := by omega
    have got := every_sound rows17 (j.val-544) hspan
    have index : 544 + (j.val-544) = j.val := by omega
    exact index ▸ got
  by_cases h18 : j.val < 608
  · have hspan : j.val-576 < 32 := by omega
    have got := every_sound rows18 (j.val-576) hspan
    have index : 576 + (j.val-576) = j.val := by omega
    exact index ▸ got
  by_cases h19 : j.val < 640
  · have hspan : j.val-608 < 32 := by omega
    have got := every_sound rows19 (j.val-608) hspan
    have index : 608 + (j.val-608) = j.val := by omega
    exact index ▸ got
  by_cases h20 : j.val < 672
  · have hspan : j.val-640 < 32 := by omega
    have got := every_sound rows20 (j.val-640) hspan
    have index : 640 + (j.val-640) = j.val := by omega
    exact index ▸ got
  by_cases h21 : j.val < 704
  · have hspan : j.val-672 < 32 := by omega
    have got := every_sound rows21 (j.val-672) hspan
    have index : 672 + (j.val-672) = j.val := by omega
    exact index ▸ got
  have hspan : j.val-704 < 11 := by omega
  have got := every_sound rows22 (j.val-704) hspan
  have index : 704 + (j.val-704) = j.val := by omega
  exact index ▸ got

theorem all_columns (d : Fin 22) : validColumn d.val = true := by
  by_cases h0 : d.val = 0
  · rw [h0]
    exact column0
  by_cases h1 : d.val = 1
  · rw [h1]
    exact column1
  by_cases h2 : d.val = 2
  · rw [h2]
    exact column2
  by_cases h3 : d.val = 3
  · rw [h3]
    exact column3
  by_cases h4 : d.val = 4
  · rw [h4]
    exact column4
  by_cases h5 : d.val = 5
  · rw [h5]
    exact column5
  by_cases h6 : d.val = 6
  · rw [h6]
    exact column6
  by_cases h7 : d.val = 7
  · rw [h7]
    exact column7
  by_cases h8 : d.val = 8
  · rw [h8]
    exact column8
  by_cases h9 : d.val = 9
  · rw [h9]
    exact column9
  by_cases h10 : d.val = 10
  · rw [h10]
    exact column10
  by_cases h11 : d.val = 11
  · rw [h11]
    exact column11
  by_cases h12 : d.val = 12
  · rw [h12]
    exact column12
  by_cases h13 : d.val = 13
  · rw [h13]
    exact column13
  by_cases h14 : d.val = 14
  · rw [h14]
    exact column14
  by_cases h15 : d.val = 15
  · rw [h15]
    exact column15
  by_cases h16 : d.val = 16
  · rw [h16]
    exact column16
  by_cases h17 : d.val = 17
  · rw [h17]
    exact column17
  by_cases h18 : d.val = 18
  · rw [h18]
    exact column18
  by_cases h19 : d.val = 19
  · rw [h19]
    exact column19
  by_cases h20 : d.val = 20
  · rw [h20]
    exact column20
  have h : d.val = 21 := by omega
  rw [h]
  exact column21

theorem four_deletions_fold (a b c d : Fin 22) (ab : a < b) (bc : b < c) (cd : c < d) :
    ∃ f : Fin 29 → Fin 3, ∀ i : Fin 22, i ≠ a → i ≠ b → i ≠ c → i ≠ d → Rainbow f i := by
  let j := selected a.val b.val c.val d.val
  have atC := every_sound (all_columns d) c.val cd
  have atB := every_sound atC b.val bc
  have atA := every_sound atB a.val ab
  have fits : Fits j.val a.val b.val c.val d.val := of_decide_eq_true atA
  refine ⟨hue j.val,?_⟩
  intro i na nb nc nd
  have certified := every_sound (all_rows j) i.val i.isLt
  have checked : Excused j.val i.val ∨ Rainbow (hue j.val) (asFace i.val) :=
    of_decide_eq_true certified
  have faceEq : asFace i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [faceEq] at checked
  rcases checked with ⟨k,hk⟩ | ok
  · have atK := fits k
    rw [← hk] at atK
    rcases atK with ha | hb | hc | hd
    · exact (na (Fin.ext ha)).elim
    · exact (nb (Fin.ext hb)).elim
    · exact (nc (Fin.ext hc)).elim
    · exact (nd (Fin.ext hd)).elim
  · exact ok

end W868.NineteenCover

#print axioms W868.NineteenCover.all_rows
#print axioms W868.NineteenCover.all_columns
#print axioms W868.NineteenCover.four_deletions_fold

namespace W868.NineteenCover

open W868.SmallestNonfold.Data (face)

def hostBadSizes : Set ℕ := {k | ∃ F : Finset (Fin 22), F.card = k ∧
    ¬∃ f : Fin 29 → Fin 3, ∀ i ∈ F, Rainbow f i}

theorem all_eighteen_fold (F : Finset (Fin 22)) (few : F.card ≤ 18) :
    ∃ f : Fin 29 → Fin 3, ∀ i ∈ F, Rainbow f i := by
  let left := Finset.univ \ F
  have lim : 4 ≤ left.card := by
    change 4 ≤ (Finset.univ \ F).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨B,sub,sz⟩ := Finset.exists_subset_card_eq lim
  let e : Fin 4 ≃o ↥B := B.orderIsoOfFin sz
  let v (k : Fin 4) : Fin 22 := (e k).val
  have mono : StrictMono v := fun _ _ h => e.strictMono h
  obtain ⟨f,good⟩ := four_deletions_fold (v 0) (v 1) (v 2) (v 3)
    (mono (by decide)) (mono (by decide)) (mono (by decide))
  refine ⟨f,?_⟩
  intro i hi
  have ne (k : Fin 4) : i ≠ v k := by
    intro h
    have missing : v k ∉ F := (Finset.mem_sdiff.mp (sub (e k).property)).2
    exact missing (h ▸ hi)
  exact good i (ne 0) (ne 1) (ne 2) (ne 3)

/-- Minimum over ALL subfamilies of the 22 listed triangles of this host,
not just subfamilies contained in the previously saved nineteen. -/
theorem least_host_faces : IsLeast hostBadSizes 19 := by
  constructor
  · let F := Finset.univ.image W868.SmallestNonfold.Nineteen.chosen
    refine ⟨F, ?_, ?_⟩
    · change (Finset.univ.image W868.SmallestNonfold.Nineteen.chosen).card = 19
      decide
    · rintro ⟨f,good⟩
      apply W868.SmallestNonfold.Nineteen.noThreeColoring
      refine ⟨f,?_⟩
      rintro a b c ⟨k,hk⟩
      have h := good (W868.SmallestNonfold.Nineteen.chosen k)
        (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
      unfold Rainbow at h
      rw [hk] at h
      exact h
  · rintro k ⟨F,card,bad⟩
    by_contra h
    exact bad (all_eighteen_fold F (by omega))

end W868.NineteenCover

#print axioms W868.NineteenCover.all_eighteen_fold
#print axioms W868.NineteenCover.least_host_faces
