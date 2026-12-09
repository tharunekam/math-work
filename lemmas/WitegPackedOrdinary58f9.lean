import Complete10949
import Complete15373
import Complete15629

/-! Three packed cells for the ordinary Erdős 1052 dispatcher at exponent 53.
The cells occur at zero-based indices 287, 466, and 477 of the original table. -/

namespace WitegPackedOrdinary58f9
open WitegForest WitegNumericInstructions WitegRejectedCover

theorem row10949 :
    test .ordinary 10949 0x1e03aebafbbeaed7d5beddb5f7fdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b = true ∧
    (searchMode 10949 53 .ordinary).unresolved = 0 :=
  ⟨Exact10949.exact_test, Exact10949.exact_closed⟩

theorem row15373 :
    test .ordinary 15373 0x780fed75b7fd58dd75afffb56df6bb68ebada36bdbdebbbddef7d5a37db6b5b2d = true ∧
    (searchMode 15373 53 .ordinary).unresolved = 0 :=
  ⟨Exact15373.exact_test, Exact15373.exact_closed⟩

theorem row15629 :
    test .ordinary 15629 0x780eff7fd5f7b5b433d6ebfffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b31 = true ∧
    (searchMode 15629 53 .ordinary).unresolved = 0 :=
  ⟨Exact15629.exact_test, Exact15629.exact_closed⟩

#print axioms row10949
#print axioms row15373
#print axioms row15629

set_option maxRecDepth 100000 in
private theorem partition_ordinary :
    ordinaryRows = ordinaryRows.take 287 ++ (10949 :: ((ordinaryRows.drop 288).take 178 ++
      (15373 :: ((ordinaryRows.drop 467).take 10 ++ (15629 :: ordinaryRows.drop 478))))) := by
  decide +kernel

/-- The four premises cover the other 846 ordinary rows, in their original order. -/
theorem ordinary_of_remaining_segments
    (before : RowProofs .ordinary (ordinaryRows.take 287))
    (middle₁ : RowProofs .ordinary ((ordinaryRows.drop 288).take 178))
    (middle₂ : RowProofs .ordinary ((ordinaryRows.drop 467).take 10))
    (afterRows : RowProofs .ordinary (ordinaryRows.drop 478)) :
    RowProofs .ordinary ordinaryRows := by
  have insertRow {xs ys : List Nat} {w : Nat} (front : RowProofs .ordinary xs)
      (row : (searchMode w 53 .ordinary).unresolved = 0) (back : RowProofs .ordinary ys) :
      RowProofs .ordinary (xs ++ (w :: ys)) :=
    splice (left := xs) (right := w :: ys) front ⟨row, back⟩
  apply Eq.mpr (congrArg (RowProofs .ordinary) partition_ordinary)
  exact insertRow before row10949.2
    (insertRow middle₁ row15373.2 (insertRow middle₂ row15629.2 afterRows))

#print axioms ordinary_of_remaining_segments

end WitegPackedOrdinary58f9
