prelude
import Init

namespace FleetHelpers.TenHoleDeck

/-- The thirteen signed degrees have a total of two units above 37. -/
theorem slackPatterns (ones twos : Nat) (h : ones + 2 * twos = 2) :
    (ones = 2 ∧ twos = 0) ∨ (ones = 0 ∧ twos = 1) := by omega

/-- With largest twelve-point deletion 132, each ordinary degree is at least 39.
The extra term is the total excess in hole degrees above the indicated minima. -/
theorem tightFive (tight heavy ones twos extra : Nat)
    (count : tight + heavy + ones + twos = 13) (slack : ones + 2 * twos = 2)
    (inc : 2 * tight + 3 * heavy + ones + extra = 30) : 5 ≤ tight := by omega

/-- If the hole incidences at the minimal regular vertices are disjoint, all
degrees are determined. In particular, the six remaining regular vertices each
have hole degree three, since their nonnegative total excess is zero. -/
theorem separatedProfile (tight heavy ones twos extra : Nat)
    (count : tight + heavy + ones + twos = 13) (slack : ones + 2 * twos = 2)
    (inc : 2 * tight + 3 * heavy + ones + extra = 30) (cap : 2 * tight ≤ 10) :
    tight = 5 ∧ heavy = 6 ∧ ones = 2 ∧ twos = 0 ∧ extra = 0 := by omega

/-- The two roots are regular and deleting either produces a signed-regular
twelve-point template. For an old vertex of slack s, its signed degree in the
twice-deleted graph depends only on the weight of its triple with the roots. -/
theorem retainedDegree (s w qx qy : Int) (x : 37 + s - qx = 31)
    (y : 37 + s - qy = 31) :
    (37+s) - qx - qy + w = 25 - s + w := by omega

theorem retainedCeiling (s w : Int) (hs : 0 ≤ s) (hw : w ≤ 1) :
    25 - s + w ≤ 26 := by omega

theorem sharedHoleDegree (s : Int) : 25 - s + (-1) = 24 - s := by omega

/-- Deleting two certified regular vertices removes 37 signed incidences at
each of them and adds back their signed codegree of six. -/
theorem pairDeletion : (161 : Int) - 37 - 37 + 6 = 93 := by decide

theorem twoDoubleParents (c holes edges : Int) (hc : 1 ≤ c) (hu : c ≤ 2)
    (hh : holes = 10 - 2 - 2 + c) (he : edges - holes = 93) :
    (edges = 100 ∧ holes = 7) ∨ (edges = 101 ∧ holes = 8) := by omega

theorem mixedParents (c holes edges : Int) (hc : 1 ≤ c) (hu : c ≤ 2)
    (hh : holes = 10 - 2 - 3 + c) (he : edges - holes = 93) :
    (edges = 99 ∧ holes = 6) ∨ (edges = 100 ∧ holes = 7) := by omega

/-- With a shared hole, deletion of its three vertices gives F10 = 69+s.
This uses the exact triple weight -1 and makes no ten-point bound assumption. -/
theorem sharedHoleTriple (s : Int) :
    (161 : Int) - (37 + 37 + (37+s)) + (6 + (6+s) + (6+s)) - (-1) = 69+s := by omega

end FleetHelpers.TenHoleDeck
