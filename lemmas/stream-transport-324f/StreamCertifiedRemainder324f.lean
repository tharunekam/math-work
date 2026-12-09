import StreamRemainder324f
import WitegGuardedThirty324f
import WitegPackedOrdinary58f9

namespace WitegNumericRemainder324f
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
theorem thirty_checked : thirty.all (accepts .ordinary) = true := by
  have h : verify .ordinary (thirty.map Prod.fst) (thirty.map Prod.snd) = true :=
    WitegGuardedThirty324f.verified
  rw [verify_zip .ordinary (thirty.map Prod.fst) (thirty.map Prod.snd) (by simp)] at h
  exact h

theorem previousThree_checked : previousThree.all (accepts .ordinary) = true := by
  simp only [previousThree, List.all_cons, List.all_nil, accepts, Bool.and_eq_true]
  exact ⟨WitegPackedOrdinary58f9.row10949.1, WitegPackedOrdinary58f9.row15373.1,
    WitegPackedOrdinary58f9.row15629.1, trivial⟩

theorem checked33 : (thirty ++ previousThree).all (accepts .ordinary) = true := by
  rw [List.all_append, thirty_checked, previousThree_checked]
  rfl

theorem ordinary_from_816 :
    verify .ordinary ordinaryRows ordinaryCells = true ↔
      (remaining (thirty ++ previousThree)).all (accepts .ordinary) = true :=
  exact_remainder _ checked33

theorem finish_from_816_and_six
    (ordinary : (remaining (thirty ++ previousThree)).all (accepts .ordinary) = true)
    (six : verify .sixHoles sixHoleRows sixHolesCells = true) : RowsClosed :=
  finish (ordinary_from_816.mpr ordinary) six

#print axioms checked33
#print axioms ordinary_from_816
#print axioms finish_from_816_and_six
end WitegNumericRemainder324f
