import PureNumericDefault

/-! Combine checked cells with already proved contiguous pieces of the ordinary table. -/

namespace WitegNumericAssembly
open WitegForest WitegNumericInstructions WitegRejectedCover

theorem insertChecked {m : Mode} {left right : List Nat} {w cell : Nat}
    (before : RowProofs m left) (checked : test m w cell = true) (after : RowProofs m right) :
    RowProofs m (left ++ (w :: right)) :=
  splice (left := left) (right := w :: right) before ⟨single m w cell checked, after⟩

theorem ordinaryWithThree {a b c d : List Nat} {x y z : Nat}
    (ha : RowProofs .ordinary a) (hb : RowProofs .ordinary b)
    (hc : RowProofs .ordinary c) (hd : RowProofs .ordinary d)
    (hx : test .ordinary 10949 x = true) (hy : test .ordinary 15373 y = true)
    (hz : test .ordinary 15629 z = true) :
    RowProofs .ordinary (a ++ (10949 :: (b ++ (15373 :: (c ++ (15629 :: d)))))) :=
  insertChecked ha hx (insertChecked hb hy (insertChecked hc hz hd))

theorem verifyAppend {m : Mode} {left leftCells right rightCells : List Nat}
    (hl : verify m left leftCells = true) (hr : verify m right rightCells = true) :
    verify m (left ++ right) (leftCells ++ rightCells) = true := by
  induction left generalizing leftCells with
  | nil =>
    cases leftCells with
    | nil => exact hr
    | cons c cs => simp [verify] at hl
  | cons w ws ih =>
    cases leftCells with
    | nil => simp [verify] at hl
    | cons c cs =>
      simp only [verify, Bool.and_eq_true] at hl
      change (test m w c && verify m (ws ++ right) (cs ++ rightCells)) = true
      simp only [Bool.and_eq_true]
      refine ⟨hl.1, ?_⟩
      apply ih
      exact hl.2

theorem verifyInsert {m : Mode} {left leftCells right rightCells : List Nat} {w cell : Nat}
    (hl : verify m left leftCells = true) (hc : test m w cell = true)
    (hr : verify m right rightCells = true) :
    verify m (left ++ (w :: right)) (leftCells ++ (cell :: rightCells)) = true := by
  apply verifyAppend (right := w :: right) (rightCells := cell :: rightCells) hl
  change (test m w cell && verify m right rightCells) = true
  simp only [Bool.and_eq_true]
  exact ⟨hc, hr⟩

#print axioms insertChecked
#print axioms ordinaryWithThree
#print axioms verifyAppend
#print axioms verifyInsert

end WitegNumericAssembly
