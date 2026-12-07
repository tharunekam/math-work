prelude
import Init.Omega

namespace MO515077.CollarArithmetic

/-- Combine the three physical face counts in one connected upper component. -/
theorem mixed_component
    (faces pieces faceRank shared unshared rank isolated badShared badUnshared outside
      high contacts delta : Int)
    (hShared : shared = faces - pieces + faceRank)
    (hUnshared : unshared = faces + 2 * pieces - 2 * faceRank)
    (hHigh : high ≤ unshared + badShared + outside)
    (hContacts : 2 * (shared - badShared) - faces ≤ contacts)
    (hEuler : delta = 2 * rank + faceRank - pieces - 2 + isolated -
      (badShared + badUnshared + outside)) :
    4 * delta + (high - contacts) ≤
      8 * (rank - 1) + 4 * isolated - badShared - 4 * badUnshared - 3 * outside := by
  omega

/-- Allow every deep exceptional pair two sites in the preceding component inequality. -/
theorem mixed_depth
    (delta high contacts rank isolated badShared badUnshared outside deep : Int)
    (h : 4*delta + (high-contacts) ≤
      8*(rank-1) + 4*isolated - badShared - 4*badUnshared - 3*outside)
    (hDeep : deep ≤ 2*(badShared + badUnshared + outside))
    (hb : 0 ≤ badUnshared) (hu : 0 ≤ outside) :
    8*delta + 2*(high-contacts) + deep ≤ 16*(rank-1) + 8*isolated := by
  omega

/-- The weighted last two cuts suffice when three actual predecessors per terminal are found. -/
theorem cubic_penultimate
    (terminal penultimate preceding : Nat)
    (hCuts : 3 * penultimate ≤ 3 * terminal + 2 * preceding)
    (hPredecessors : 3 * terminal ≤ penultimate) :
    penultimate ≤ preceding := by
  omega

end MO515077.CollarArithmetic

#print axioms MO515077.CollarArithmetic.mixed_component
#print axioms MO515077.CollarArithmetic.mixed_depth
#print axioms MO515077.CollarArithmetic.cubic_penultimate
