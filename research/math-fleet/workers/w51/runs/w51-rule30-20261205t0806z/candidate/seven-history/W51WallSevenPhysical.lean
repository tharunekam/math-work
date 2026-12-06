import W51WallSevenReset
import W51WallFullFibre

/-! Observe one terminal block of exactly 4k−2⌊k/7⌋ cells. All k preceding physical
western rays then agree beyond it. Any realized terminal row with
that block admits a finite predecessor for every choice of k driving
bits and every choice of the k observed western-neighbor bits. -/
namespace W51.WallSevenPhysical

open W51.WallCascadePhysical W51.WallSevenReset W51.ForcedHalf
open W51.WallFullFibre W51.WallReverse

theorem earlier_rays {w v X Y} (ex : Evolves w X) (ey : Evolves v Y) (a b k d : Nat)
    (word : read (X (a+k)) d (4*k-2*(k/7))=efficient k)
    (same : ∀ j, d≤j → X (a+k) j=Y (b+k) j) (h t : Nat) (ht : t<k) :
    X (a+t) (d+(4*k-2*(k/7))+h)=Y (b+t) (d+(4*k-2*(k/7))+h) :=
  row_agreement_of_reset ex ey a b k d (4*k-2*(k/7)) (efficient k) (closes k) word same h t ht

theorem all_codes {w X} (ex : Evolves w X) (k d : Nat) (positive : 0<k)
    (finite : ∃ K, ∀ j, K≤j → X 0 j=false)
    (word : read (X k) d (4*k-2*(k/7))=efficient k) (v b : Nat → Bool) :
    let u := lift v b k (X k)
    (∃ K, ∀ j, K≤j → u j=false) ∧
      simulate v u k=X k ∧ (∀ t, t<k → simulate v u t 0=b t) ∧
      ∀ j, d+(4*k-2*(k/7))≤j → u j=X 0 j :=
  all_histories_of_reset ex k d (4*k-2*(k/7)) (efficient k) (closes k) positive finite word v b

#print axioms earlier_rays
#print axioms all_codes
end W51.WallSevenPhysical
