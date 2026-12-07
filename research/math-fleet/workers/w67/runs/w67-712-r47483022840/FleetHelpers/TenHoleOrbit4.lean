prelude
import FleetHelpers.TenHoleSubsetCertificate

namespace FleetHelpers.TenHoleOrbit4
open WordSampling TenHoleSubsetCertificate

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The orbit represented by hole masks 7, 388, 648, 3080, 1168, 6160, 1568, 4384, 2368, 4672. -/
def rows : List Row := [
  ⟨25, false, 23, -1⟩,
  ⟨26, false, 1, -1⟩,
  ⟨41, false, 41, -1⟩,
  ⟨42, false, 1, -1⟩,
  ⟨49, false, 13, -1⟩,
  ⟨50, false, 1, -1⟩,
  ⟨57, true, 5, 3⟩,
  ⟨73, false, 13, -1⟩,
  ⟨74, false, 1, -1⟩,
  ⟨81, false, 5, -1⟩,
  ⟨82, false, 1, -1⟩,
  ⟨89, true, 2, 3⟩,
  ⟨97, false, 13, -1⟩,
  ⟨98, false, 1, -1⟩,
  ⟨105, true, 5, 3⟩,
  ⟨113, true, 2, 3⟩,
  ⟨137, false, 7, -1⟩,
  ⟨145, false, 5, -1⟩,
  ⟨153, true, 5, 3⟩,
  ⟨521, false, 23, -1⟩,
  ⟨522, false, 1, -1⟩,
  ⟨545, false, 21, -1⟩,
  ⟨546, false, 1, -1⟩,
  ⟨553, true, 15, 3⟩,
  ⟨577, false, 11, -1⟩,
  ⟨578, false, 1, -1⟩,
  ⟨585, true, 5, 3⟩,
  ⟨609, true, 5, 3⟩,
  ⟨1033, false, 28, -1⟩,
  ⟨1034, false, 1, -1⟩,
  ⟨1041, false, 16, -1⟩,
  ⟨1042, false, 1, -1⟩,
  ⟨1049, true, 10, 3⟩,
  ⟨1057, false, 21, -1⟩,
  ⟨1058, false, 1, -1⟩,
  ⟨1065, true, 15, 3⟩,
  ⟨1073, true, 5, 3⟩,
  ⟨1177, false, 4, -7⟩,
  ⟨1577, false, 6, -7⟩,
  ⟨1578, false, 1, -7⟩,
  ⟨1592, false, 3, -4⟩,
  ⟨1640, false, 3, -4⟩,
  ⟨1656, false, 2, -9⟩,
  ⟨1659, true, 1, 35⟩,
  ⟨1673, true, 2, 7⟩,
  ⟨1689, false, 1, -14⟩]

/-- All non-hole triple masks used by the selected inequalities. -/
def triples : List Nat := [
  11, 19, 25, 26, 35, 41, 42, 49, 50, 56, 67, 73,
  74, 81, 82, 88, 97, 98, 104, 112, 137, 145, 152, 515,
  521, 522, 529, 530, 536, 545, 546, 552, 560, 577, 578, 584,
  592, 608, 641, 656, 1027, 1033, 1034, 1041, 1042, 1048, 1057, 1058,
  1064, 1072, 1089, 1090, 1096, 1104, 1120, 1153, 1160, 1537, 1538, 1544,
  1552, 1600, 1664]

theorem strictCertificate : separates rows triples := by decide

theorem impossible (denominator : Int) (hd : 0 < denominator) (value : Nat → Int)
    (box : ∀ t, t ∈ triples → 0 ≤ value t ∧ value t ≤ denominator)
    (bounds : ∀ r, r ∈ rows →
      total triples (fun t => entry r t * value t) ≤ denominator * r.bound) : False :=
  TenHoleSubsetCertificate.impossible rows triples strictCertificate denominator hd value box bounds

end FleetHelpers.TenHoleOrbit4
