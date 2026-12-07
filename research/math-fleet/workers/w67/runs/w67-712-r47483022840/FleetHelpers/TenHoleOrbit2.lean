prelude
import FleetHelpers.TenHoleSubsetCertificate

namespace FleetHelpers.TenHoleOrbit2
open WordSampling TenHoleSubsetCertificate

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The orbit represented by hole masks 7, 388, 648, 3080, 784, 5136, 1184, 6176, 2624, 4416. -/
def rows : List Row := [
  ⟨25, false, 5, -1⟩,
  ⟨41, false, 10, -1⟩,
  ⟨49, false, 5, -1⟩,
  ⟨57, true, 2, 3⟩,
  ⟨73, false, 4, -1⟩,
  ⟨81, false, 3, -1⟩,
  ⟨89, true, 1, 3⟩,
  ⟨97, false, 3, -1⟩,
  ⟨105, true, 1, 3⟩,
  ⟨113, true, 1, 3⟩,
  ⟨521, false, 2, -1⟩,
  ⟨529, false, 2, -1⟩,
  ⟨537, true, 1, 3⟩,
  ⟨577, false, 2, -1⟩,
  ⟨585, true, 1, 3⟩,
  ⟨593, true, 1, 3⟩,
  ⟨1033, false, 4, -1⟩,
  ⟨1041, false, 3, -1⟩,
  ⟨1049, true, 1, 3⟩,
  ⟨1057, false, 5, -1⟩,
  ⟨1065, true, 3, 3⟩,
  ⟨1073, true, 1, 3⟩,
  ⟨2057, false, 5, -1⟩,
  ⟨2081, false, 6, -1⟩,
  ⟨2089, true, 4, 3⟩,
  ⟨2113, false, 2, -1⟩,
  ⟨2121, true, 1, 3⟩,
  ⟨2145, true, 1, 3⟩,
  ⟨2680, false, 1, -9⟩,
  ⟨3113, false, 2, -7⟩,
  ⟨3121, true, 1, 7⟩,
  ⟨3128, false, 1, -4⟩]

/-- All non-hole triple masks used by the selected inequalities. -/
def triples : List Nat := [
  25, 41, 49, 56, 73, 81, 88, 97, 104, 112, 521, 529,
  536, 552, 560, 577, 584, 592, 608, 1033, 1041, 1048, 1057, 1064,
  1072, 2057, 2065, 2072, 2081, 2088, 2096, 2113, 2120, 2128, 2144, 2568,
  2576, 2592, 3073, 3088, 3104]

theorem strictCertificate : separates rows triples := by decide

theorem impossible (denominator : Int) (hd : 0 < denominator) (value : Nat → Int)
    (box : ∀ t, t ∈ triples → 0 ≤ value t ∧ value t ≤ denominator)
    (bounds : ∀ r, r ∈ rows →
      total triples (fun t => entry r t * value t) ≤ denominator * r.bound) : False :=
  TenHoleSubsetCertificate.impossible rows triples strictCertificate denominator hd value box bounds

end FleetHelpers.TenHoleOrbit2
