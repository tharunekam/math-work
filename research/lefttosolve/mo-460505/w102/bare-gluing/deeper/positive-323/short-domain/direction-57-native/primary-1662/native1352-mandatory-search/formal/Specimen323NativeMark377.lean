import NativeMarkedPairs

namespace PlaneTranslateCertificate.NativeMark

open PlaneTranslateCertificate

/-- Signed joins and translated intersections on the original marked points exclude this total. -/
theorem specimen323_bare_excludes_377_1891 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P250 P361 : Plane)
    (p250x568 : I.member P250 568)
    (p250x850 : I.member P250 850)
    (p250x122 : I.member P250 122)
    (sigma1443 : D 1443 = 349)
    (sigma1418 : D 1418 = 2108)
    (sigma1215 : D 1215 = 999)
    (p361x568 : I.member P361 568)
    (p361x1861 : I.member P361 1861)
    (p361x364 : I.member P361 364)
    (sigma137 : D 137 = 472)
    (p361x484 : I.member P361 484)
    (sigma405 : D 405 = 1055)
    (p361x0 : I.member P361 0)
    (sigma1131 : D 1131 = 650)
    (p361x122 : I.member P361 122)
    (p250x363 : I.member P250 363)
    (p250x0 : I.member P250 0)
    (e361x283 : ¬ I.member P361 283)
    : D 377 ≠ 1891 := by
  intro assumed
  have other := otherAxes I D C E 0 377 1553 377 1011 916 1891 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) assumed
  have j1 : I.member P250 1241 := closedJoin I D C P250 568 850 1241 1011 1891 (by decide) p250x568 p250x850 (by decide) other.1 (by decide)
  have j2 : I.member P250 2022 := closedJoin I D C P250 122 1241 2022 1443 349 (by decide) p250x122 j1 (by decide) sigma1443 (by decide)
  have j3 : I.member P250 1540 := closedJoin I D C P250 850 2022 1540 1418 2108 (by decide) p250x850 j2 (by decide) sigma1418 (by decide)
  have j4 : I.member P250 2053 := closedJoin I D C P250 568 1540 2053 1215 999 (by decide) p250x568 j3 (by decide) sigma1215 (by decide)
  have j5 : I.member P361 311 := closedJoin I D C P361 568 1861 311 1011 1891 (by decide) p361x568 p361x1861 (by decide) other.1 (by decide)
  have j6 : I.member P361 646 := closedJoin I D C P361 364 311 646 137 472 (by decide) p361x364 j5 (by decide) sigma137 (by decide)
  have j7 : I.member P361 1131 := closedJoin I D C P361 484 646 1131 405 1055 (by decide) p361x484 j6 (by decide) sigma405 (by decide)
  have j8 : I.member P361 1823 := closedJoin I D C P361 0 1131 1823 1131 650 (by decide) p361x0 j7 (by decide) sigma1131 (by decide)
  have j9 : I.member P361 1607 := closedJoin I D C P361 122 1823 1607 1215 999 (by decide) p361x122 j8 (by decide) sigma1215 (by decide)
  have line10 := commonLine I D E P250 P361 283 363 568 1540 0 646 122 1823 283
    p250x363 p250x568 j3 p250x0 j6 p361x122 j8 e361x283 (by decide) (by decide) (by decide) (by decide)
  have line11 := commonLine I D E P250 P361 283 363 568 2053 0 646 122 1607 283
    p250x363 p250x568 j4 p250x0 j6 p361x122 j9 e361x283 (by decide) (by decide) (by decide) (by decide)
  have derived12 : D 322 = 1499 := by
    have h := (E.sums 646 122 1823 line10).1
    have a : pairAxis (646 : Fin 2187).val (122 : Fin 2187).val = 322 := by decide
    have b : tripleSum (646 : Fin 2187).val (122 : Fin 2187).val (1823 : Fin 2187).val = 1499 := by decide
    simpa only [a, b] using h
  have derived13 : D 322 = 2012 := by
    have h := (E.sums 646 122 1607 line11).1
    have a : pairAxis (646 : Fin 2187).val (122 : Fin 2187).val = 322 := by decide
    have b : tripleSum (646 : Fin 2187).val (122 : Fin 2187).val (1607 : Fin 2187).val = 2012 := by decide
    simpa only [a, b] using h
  exact (by decide : (1499 : Nat) ≠ 2012) (derived12.symm.trans derived13)

end PlaneTranslateCertificate.NativeMark
