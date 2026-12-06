import SignedJoinTrace

namespace PlaneTranslateCertificate.SignedJoinTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-
Specimen 323 under D(1297)=33, primary 1660, original native support-19
case 72, fragment 112. The archived support-24 row 245 contributed precisely
D(1286)=0 to this certificate. The other fourteen signed values and the
seven initial memberships are hypotheses so the implication can be used
for every other configuration supplying the same physical facts.

Original 21 joins and the ordered catalogue of 28 distinct points:
hosted-native-1660-72/records/072/24-245.json
at f819e3a3237947e07e91c2e3fd7ad2e531e8a32b.
-/

private def signs72 : List (Nat × Nat) :=
  [(1286, 0), (1256, 1936), (1448, 189), (1443, 349), (1045, 0), (82, 92), (1416, 1842), (81, 810), (1313, 189), (928, 0), (137, 472), (1021, 1865), (3, 1856), (27, 32), (356, 1102)]

private def seeds72 : List (Fin 2187) :=
  [0, 3, 8, 30, 735, 1750, 1862]

private def trace72 : List Step :=
  [⟨0, 1750, 1286, 0, 1286⟩,
   ⟨30, 1286, 1256, 1936, 1442⟩,
   ⟨3, 1442, 1448, 189, 1780⟩,
   ⟨8, 1442, 1443, 349, 2142⟩,
   ⟨0, 1780, 1256, 1936, 165⟩,
   ⟨30, 1780, 1286, 0, 1226⟩,
   ⟨735, 1780, 1045, 0, 530⟩,
   ⟨1862, 1780, 82, 92, 1763⟩,
   ⟨735, 2142, 1416, 1842, 2151⟩,
   ⟨3, 165, 81, 810, 894⟩,
   ⟨1442, 165, 1286, 0, 1915⟩,
   ⟨165, 1226, 1313, 189, 1753⟩,
   ⟨1226, 2151, 928, 0, 622⟩,
   ⟨30, 1915, 1313, 189, 1280⟩,
   ⟨1862, 1915, 137, 472, 2161⟩,
   ⟨894, 1915, 1021, 1865, 1603⟩,
   ⟨1750, 1753, 3, 1856, 1305⟩,
   ⟨1780, 1753, 27, 32, 1746⟩,
   ⟨1915, 1753, 81, 810, 457⟩,
   ⟨165, 622, 356, 1102, 1368⟩,
   ⟨1286, 1280, 3, 1856, 112⟩]

private def output72 : List (Fin 2187) :=
  [112, 1368, 457, 1746, 1305, 1603, 2161, 1280, 622, 1753, 1915, 894, 2151, 1763, 530, 1226, 165, 2142, 1780, 1442, 1286, 0, 3, 8, 30, 735, 1750, 1862]

/-- Fourteen signed values and the seven certified members of fragment 112
make the short direction 1286 impossible in any plane of capacity 27. -/
theorem specimen323_primary1660_case72_nonshort1286 {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (P : Plane)
    (cap : ∀ ls : List (Fin 2187), ls.Nodup → (∀ x ∈ ls, I.member P x) → ls.length ≤ 27)
    (s1256 : D 1256 = 1936)
    (s1448 : D 1448 = 189)
    (s1443 : D 1443 = 349)
    (s1045 : D 1045 = 0)
    (s82 : D 82 = 92)
    (s1416 : D 1416 = 1842)
    (s81 : D 81 = 810)
    (s1313 : D 1313 = 189)
    (s928 : D 928 = 0)
    (s137 : D 137 = 472)
    (s1021 : D 1021 = 1865)
    (s3 : D 3 = 1856)
    (s27 : D 27 = 32)
    (s356 : D 356 = 1102)
    (h0 : I.member P 0)
    (h3 : I.member P 3)
    (h8 : I.member P 8)
    (h30 : I.member P 30)
    (h735 : I.member P 735)
    (h1750 : I.member P 1750)
    (h1862 : I.member P 1862) : D 1286 ≠ 0 := by
  intro s1286
  have hs : Facts (fun a : Nat × Nat => D a.1 = a.2) signs72 :=
    ⟨s1286, s1256, s1448, s1443, s1045, s82, s1416, s81, s1313, s928, s137, s1021, s3, s27, s356, True.intro⟩
  have hm : Facts (I.member P) seeds72 :=
    ⟨h0, h3, h8, h30, h735, h1750, h1862, True.intro⟩
  exact capacity_contradiction I D C P 27 cap signs72 trace72 seeds72 output72 hs hm
    (by decide) (by decide) (by decide)

end PlaneTranslateCertificate.SignedJoinTrace

#print axioms PlaneTranslateCertificate.SignedJoinTrace.specimen323_primary1660_case72_nonshort1286
