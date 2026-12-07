prelude
import FleetHelpers.TenHoleSubsetCertificate

namespace FleetHelpers.TenHoleOrbit3
open WordSampling TenHoleSubsetCertificate

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The orbit represented by hole masks 7, 388, 648, 3080, 1168, 4624, 2336, 5152, 2624, 4416. -/
def rows : List Row := [
  ⟨25, false, 54, -1⟩,
  ⟨41, false, 4, -1⟩,
  ⟨73, false, 13, -1⟩,
  ⟨97, false, 14, -1⟩,
  ⟨105, true, 2, 3⟩,
  ⟨137, false, 24, -1⟩,
  ⟨145, false, 24, -1⟩,
  ⟨153, true, 21, 3⟩,
  ⟨289, false, 6, -1⟩,
  ⟨321, false, 7, -1⟩,
  ⟨353, true, 6, 3⟩,
  ⟨521, false, 24, -1⟩,
  ⟨529, false, 18, -1⟩,
  ⟨537, true, 15, 3⟩,
  ⟨577, false, 6, -1⟩,
  ⟨585, true, 5, 3⟩,
  ⟨665, false, 6, -7⟩,
  ⟨1033, false, 18, -1⟩,
  ⟨1041, false, 18, -1⟩,
  ⟨1049, true, 15, 3⟩,
  ⟨1177, false, 6, -7⟩,
  ⟨1688, false, 9, -5⟩,
  ⟨1689, true, 3, 14⟩,
  ⟨1793, false, 3, -3⟩,
  ⟨2057, false, 9, -1⟩,
  ⟨2081, false, 8, -1⟩,
  ⟨2089, true, 2, 3⟩,
  ⟨2113, false, 13, -1⟩,
  ⟨2121, true, 6, 3⟩,
  ⟨2145, true, 6, 3⟩,
  ⟨2401, false, 4, -7⟩,
  ⟨2408, false, 1, -4⟩,
  ⟨2633, false, 4, -7⟩,
  ⟨2817, true, 1, 3⟩,
  ⟨2825, true, 1, 7⟩,
  ⟨2881, true, 1, 7⟩,
  ⟨2920, false, 1, -10⟩]

/-- All non-hole triple masks used by the selected inequalities. -/
def triples : List Nat := [
  25, 41, 73, 97, 104, 137, 145, 152, 265, 289, 296, 321,
  328, 352, 521, 529, 536, 552, 577, 584, 608, 641, 656, 769,
  776, 800, 832, 1033, 1041, 1048, 1153, 1160, 1281, 1537, 1544, 1552,
  1664, 1792, 2057, 2081, 2088, 2113, 2120, 2144, 2305, 2312, 2368, 2561,
  2568, 2592, 2816]

theorem strictCertificate : separates rows triples := by decide

theorem impossible (denominator : Int) (hd : 0 < denominator) (value : Nat → Int)
    (box : ∀ t, t ∈ triples → 0 ≤ value t ∧ value t ≤ denominator)
    (bounds : ∀ r, r ∈ rows →
      total triples (fun t => entry r t * value t) ≤ denominator * r.bound) : False :=
  TenHoleSubsetCertificate.impossible rows triples strictCertificate denominator hd value box bounds

end FleetHelpers.TenHoleOrbit3
