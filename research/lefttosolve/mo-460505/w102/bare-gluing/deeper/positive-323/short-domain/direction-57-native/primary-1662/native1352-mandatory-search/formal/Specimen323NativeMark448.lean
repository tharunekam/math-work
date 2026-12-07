import NativeMarkedPairs

namespace PlaneTranslateCertificate.NativeMark

open PlaneTranslateCertificate

/-- Signed joins and translated intersections on the original marked points exclude this total. -/
theorem specimen323_bare_excludes_448_847 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P266 P494 P1433 : Plane)
    (p266x89 : I.member P266 89)
    (p266x282 : I.member P266 282)
    (p266x0 : I.member P266 0)
    (sigma1217 : D 1217 = 1055)
    (sigma251 : D 251 = 327)
    (p266x438 : I.member P266 438)
    (sigma298 : D 298 = 2049)
    (p1433x87 : I.member P1433 87)
    (p1433x283 : I.member P1433 283)
    (p1433x0 : I.member P1433 0)
    (sigma1215 : D 1215 = 999)
    (p266x190 : I.member P266 190)
    (p1433x407 : I.member P1433 407)
    (p1433x1858 : I.member P1433 1858)
    (e1433x569 : ¬ I.member P1433 569)
    (p494x0 : I.member P494 0)
    (p494x1697 : I.member P494 1697)
    (e494x352 : ¬ I.member P494 352)
    : D 448 ≠ 847 := by
  intro assumed
  have j1 : I.member P266 1217 := closedJoin I D C P266 89 282 1217 448 847 (by decide) p266x89 p266x282 (by decide) assumed (by decide)
  have j2 : I.member P266 567 := closedJoin I D C P266 0 1217 567 1217 1055 (by decide) p266x0 j1 (by decide) sigma1217 (by decide)
  have j3 : I.member P266 655 := closedJoin I D C P266 89 567 655 251 327 (by decide) p266x89 j2 (by decide) sigma251 (by decide)
  have j4 : I.member P266 2021 := closedJoin I D C P266 438 655 2021 298 2049 (by decide) p266x438 j3 (by decide) sigma298 (by decide)
  have j5 : I.member P1433 1215 := closedJoin I D C P1433 87 283 1215 448 847 (by decide) p1433x87 p1433x283 (by decide) assumed (by decide)
  have j6 : I.member P1433 513 := closedJoin I D C P1433 0 1215 513 1215 999 (by decide) p1433x0 j5 (by decide) sigma1215 (by decide)
  have line7 := commonLine I D E P266 P1433 569 190 567 2021 0 513 407 1858 569
    p266x190 j2 j4 p266x0 j6 p1433x407 p1433x1858 e1433x569 (by decide) (by decide) (by decide) (by decide)
  have derived8 : D 853 = 1722 := by
    have h := (E.sums 513 407 1858 line7).2.1
    have a : pairAxis (407 : Fin 2187).val (1858 : Fin 2187).val = 853 := by decide
    have b : tripleSum (513 : Fin 2187).val (407 : Fin 2187).val (1858 : Fin 2187).val = 1722 := by decide
    simpa only [a, b] using h
  exact e494x352 (closedJoin I D C P494 0 1697 352 853 1722 (by decide) p494x0 p494x1697 (by decide) derived8 (by decide))

end PlaneTranslateCertificate.NativeMark
