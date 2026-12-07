prelude
import FleetHelpers.TenHoleSubsetCertificate

namespace FleetHelpers.TenHoleOrbit1
open WordSampling TenHoleSubsetCertificate

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- The orbit represented by hole masks 7, 388, 648, 3080, 784, 5136, 1184, 6176, 2368, 4672. -/
def rows : List Row := [
  ⟨25, false, 4, -1⟩,
  ⟨41, false, 5, -1⟩,
  ⟨49, false, 6, -1⟩,
  ⟨57, true, 1, 3⟩,
  ⟨73, false, 4, -1⟩,
  ⟨81, false, 5, -1⟩,
  ⟨89, true, 1, 3⟩,
  ⟨97, false, 4, -1⟩,
  ⟨105, true, 1, 3⟩,
  ⟨113, true, 1, 3⟩,
  ⟨521, false, 2, -1⟩,
  ⟨529, false, 2, -1⟩,
  ⟨537, true, 1, 3⟩,
  ⟨577, false, 2, -1⟩,
  ⟨585, true, 1, 3⟩,
  ⟨593, true, 1, 3⟩,
  ⟨1033, false, 3, -1⟩,
  ⟨1041, false, 3, -1⟩,
  ⟨1049, true, 1, 3⟩,
  ⟨1057, false, 4, -1⟩,
  ⟨1065, true, 2, 3⟩,
  ⟨1073, true, 2, 3⟩,
  ⟨2057, false, 2, -1⟩,
  ⟨2081, false, 2, -1⟩,
  ⟨2089, true, 1, 3⟩,
  ⟨2113, false, 2, -1⟩,
  ⟨2121, true, 1, 3⟩,
  ⟨2145, true, 1, 3⟩,
  ⟨3176, false, 1, -4⟩,
  ⟨4113, false, 4, -1⟩,
  ⟨4129, false, 3, -1⟩,
  ⟨4145, true, 2, 3⟩,
  ⟨4161, false, 3, -1⟩,
  ⟨4177, true, 2, 3⟩,
  ⟨4193, true, 1, 3⟩,
  ⟨4696, false, 1, -4⟩,
  ⟨5176, false, 1, -4⟩,
  ⟨5192, true, 1, 3⟩,
  ⟨5232, false, 1, -4⟩]

/-- All non-hole triple masks used by the selected inequalities. -/
def triples : List Nat := [
  25, 41, 49, 56, 73, 81, 88, 97, 104, 112, 521, 529,
  536, 577, 584, 592, 1033, 1041, 1048, 1057, 1064, 1072, 1096, 1104,
  1120, 2057, 2081, 2088, 2113, 2120, 2144, 3104, 3136, 4113, 4120, 4129,
  4136, 4144, 4161, 4168, 4176, 4192, 4616, 4624, 5128, 5152, 5184]

theorem strictCertificate : separates rows triples := by decide

theorem impossible (denominator : Int) (hd : 0 < denominator) (value : Nat → Int)
    (box : ∀ t, t ∈ triples → 0 ≤ value t ∧ value t ≤ denominator)
    (bounds : ∀ r, r ∈ rows →
      total triples (fun t => entry r t * value t) ≤ denominator * r.bound) : False :=
  TenHoleSubsetCertificate.impossible rows triples strictCertificate denominator hd value box bounds

end FleetHelpers.TenHoleOrbit1
