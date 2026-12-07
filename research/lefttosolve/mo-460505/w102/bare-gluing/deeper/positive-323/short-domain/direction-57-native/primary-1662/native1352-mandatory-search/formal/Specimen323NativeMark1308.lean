import NativeMarkedPairs

namespace PlaneTranslateCertificate.NativeMark

open PlaneTranslateCertificate

/-- Signed joins and translated intersections on the original marked points exclude this total. -/
theorem specimen323_bare_excludes_1308_63 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P303 P442 P548 P669 : Plane)
    (p303x173 : I.member P303 173)
    (p303x1853 : I.member P303 1853)
    (p669x1263 : I.member P669 1263)
    (p669x1860 : I.member P669 1860)
    (p303x46 : I.member P303 46)
    (p303x1779 : I.member P303 1779)
    (p303x0 : I.member P303 0)
    (e303x1736 : ¬ I.member P303 1736)
    (p548x100 : I.member P548 100)
    (p548x1833 : I.member P548 1833)
    (p548x0 : I.member P548 0)
    (p548x1382 : I.member P548 1382)
    (p669x1798 : I.member P669 1798)
    (p669x9 : I.member P669 9)
    (e669x1871 : ¬ I.member P669 1871)
    (p442x893 : I.member P442 893)
    (p442x2020 : I.member P442 2020)
    (e442x2029 : ¬ I.member P442 2029)
    : D 1308 ≠ 63 := by
  intro assumed
  have other := otherAxes I D C E 0 1308 1923 1308 1371 1326 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) assumed
  have j1 : I.member P303 1238 := closedJoin I D C P303 173 1853 1238 1326 63 (by decide) p303x173 p303x1853 (by decide) other.2 (by decide)
  have j2 : I.member P669 216 := closedJoin I D C P669 1263 1860 216 1326 63 (by decide) p669x1263 p669x1860 (by decide) other.2 (by decide)
  have line3 := commonLine I D E P303 P303 1736 1238 46 1779 0 46 1779 1238 1736
    j1 p303x46 p303x1779 p303x0 p303x46 p303x1779 j1 e303x1736 (by decide) (by decide) (by decide) (by decide)
  have derived4 : D 1273 = 0 := by
    have h := (E.sums 46 1779 1238 line3).1
    have a : pairAxis (46 : Fin 2187).val (1779 : Fin 2187).val = 1273 := by decide
    have b : tripleSum (46 : Fin 2187).val (1779 : Fin 2187).val (1238 : Fin 2187).val = 0 := by decide
    simpa only [a, b] using h
  have j5 : I.member P548 1373 := closedJoin I D C P548 100 1833 1373 1273 0 (by decide) p548x100 p548x1833 (by decide) derived4 (by decide)
  have line6 := commonLine I D E P548 P669 1798 0 1382 1373 100 1798 9 216 1871
    p548x0 p548x1382 j5 p548x100 p669x1798 p669x9 j2 e669x1871 (by decide) (by decide) (by decide) (by decide)
  have derived7 : D 1373 = 1780 := by
    have h := (E.sums 1798 9 216 line6).2.2
    have a : pairAxis (216 : Fin 2187).val (1798 : Fin 2187).val = 1373 := by decide
    have b : tripleSum (1798 : Fin 2187).val (9 : Fin 2187).val (216 : Fin 2187).val = 1780 := by decide
    simpa only [a, b] using h
  exact e442x2029 (closedJoin I D C P442 893 2020 2029 1373 1780 (by decide) p442x893 p442x2020 (by decide) derived7 (by decide))

end PlaneTranslateCertificate.NativeMark
