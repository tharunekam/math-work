import HallNineBase

namespace MO515077.HallNine

open MeetInMiddle

/-- Keep the radius and vertex explicit while the kernel checks the shared search tree. -/
structure Guard (f : Mat → Bool) (q : Mat) (k : Nat) : Prop where
  passed : allPaths nbr f q k = true

theorem Guard.seed {f : Mat → Bool} {q : Mat} (h : f q = true) : Guard f q 0 :=
  ⟨h⟩

theorem Guard.branch (f : Mat → Bool) (q : Mat) (k : Nat)
    (center : Guard f q 0)
    (hs : Guard f (step .s q) k) (hi : Guard f (step .si q) k)
    (ht : Guard f (step .t q) k) (hm : Guard f (step .ti q) k) :
    Guard f q (k+1) :=
  ⟨certify f q k center.passed hs.passed hi.passed ht.passed hm.passed⟩

#print axioms Guard.branch

end MO515077.HallNine
