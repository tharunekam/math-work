import BareCubicProjectionData323

namespace W102.BareCubic323
open W102.TernarySignedDegree

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- A linear scalar component that agrees with a cubic polynomial at the original
24 projective signed data and their negatives must vanish identically. -/
theorem no_nonzero_cubic_signed_component (L : Point → T) (lin : Additive L)
    (p : List (Term Coordinate)) (matchRows : BareLabels p L) :
    ∀ x, L x=0 := by
  have vanishes {row : Observation} (h : Matches p L row) : L (delta row)=0 := by
    have hsum := (symObserved lin h).symm.trans
      ((parallel_fibers p row.start row3.start vertical).trans (symObserved lin matchRows.at3))
    have same : L (total row)=L (total row3) := cancelTwice _ _ hsum
    rw [delta, lin.plusEq, lin.negEq, same]
    exact vanishSub _
  have zero9 := vanishes (row:=row9) matchRows.at9
  have zero15 := vanishes (row:=row15) matchRows.at15
  have zero27 := vanishes (row:=row27) matchRows.at27
  have zero33 := vanishes (row:=row33) matchRows.at33
  have zero45 := vanishes (row:=row45) matchRows.at45
  have zero81 := vanishes (row:=row81) matchRows.at81
  have zero99 := vanishes (row:=row99) matchRows.at99
  have at0 : L (axis .a 1)=0 := by
    rw [← spans0]
    simp only [witness0, vectorSum, lin.plusEq, lin.zeroEq, zero9, zero15, zero27, zero45, zero81, zero99] <;> rfl
  have at1 : L (axis .b 1)=0 := by
    rw [← spans1]
    simp only [witness1, vectorSum, lin.plusEq, lin.zeroEq, zero9, zero15, zero33, zero45, zero81, zero99] <;> rfl
  have at2 : L (axis .c 1)=0 := by
    rw [← spans2]
    simp only [witness2, vectorSum, lin.plusEq, lin.zeroEq, zero9, zero15, zero33, zero45, zero81, zero99] <;> rfl
  have at3 : L (axis .d 1)=0 := by
    rw [← spans3]
    simp only [witness3, vectorSum, lin.plusEq, lin.zeroEq, zero9, zero15, zero33, zero45] <;> rfl
  have at4 : L (axis .e 1)=0 := by
    rw [← spans4]
    simp only [witness4, vectorSum, lin.plusEq, lin.zeroEq, zero9, zero15, zero45, zero99] <;> rfl
  have at5 : L (axis .f 1)=0 := by
    rw [← spans5]
    simp only [witness5, vectorSum, lin.plusEq, lin.zeroEq, zero9, zero27, zero33, zero45, zero81, zero99] <;> rfl
  have at6 : L (axis .g 1)=0 := by
    rw [← spans6]
    simp only [witness6, vectorSum, lin.plusEq, lin.zeroEq, zero15, zero27, zero81] <;> rfl
  have basisZero (i : Coordinate) : L (axis i 1)=0 := by
    cases i
    · exact at0
    · exact at1
    · exact at2
    · exact at3
    · exact at4
    · exact at5
    · exact at6
  have scalarZero (i : Coordinate) (a : T) : L (axis i a)=0 := by
    rcases trits a with ha | ha | ha
    · rw [ha, axisZero, lin.zeroEq]
    · rw [ha, basisZero]
    · rw [ha, axisTwo, lin.plusEq, basisZero] <;> rfl
  intro x
  rw [← decomposition x]
  simp only [vectorSum, lin.plusEq, lin.zeroEq, scalarZero] <;> rfl

end W102.BareCubic323
