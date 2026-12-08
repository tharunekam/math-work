import Std

namespace PentominoOddTen

/-- For an odd side in the stable range, the five-row table excludes every
clean edge between ordinary double corners. With ten holes, the only corner
profile left has the two surpluses on diagonally opposite corners. -/
theorem diagonal_triples
    (nw ne se sw north east south west : Nat)
    (hnw : 2 ≤ nw) (hne : 2 ≤ ne) (hse : 2 ≤ se) (hsw : 2 ≤ sw)
    (budget : nw+ne+se+sw+north+east+south+west ≤ 10)
    (noN : nw=2 → ne=2 → 1 ≤ north)
    (noE : ne=2 → se=2 → 1 ≤ east)
    (noS : se=2 → sw=2 → 1 ≤ south)
    (noW : sw=2 → nw=2 → 1 ≤ west) :
    ((nw=3 ∧ ne=2 ∧ se=3 ∧ sw=2) ∨
     (nw=2 ∧ ne=3 ∧ se=2 ∧ sw=3)) ∧
    north=0 ∧ east=0 ∧ south=0 ∧ west=0 := by
  omega

end PentominoOddTen

#print axioms PentominoOddTen.diagonal_triples
