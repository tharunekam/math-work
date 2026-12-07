import NativeMarkedPairs

namespace PlaneTranslateCertificate.NativeMark

open PlaneTranslateCertificate

/-- Signed joins and translated intersections on the original marked points exclude this total. -/
theorem specimen323_bare_excludes_114_1426 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P1 P31 P126 P127 : Plane)
    (p1x123 : I.member P1 123)
    (p1x1862 : I.member P1 1862)
    (p31x16 : I.member P31 16)
    (p31x121 : I.member P31 121)
    (p127x249 : I.member P127 249)
    (p127x354 : I.member P127 354)
    (p1x3 : I.member P1 3)
    (p1x1864 : I.member P1 1864)
    (p1x1698 : I.member P1 1698)
    (p31x0 : I.member P31 0)
    (p31x127 : I.member P31 127)
    (e31x566 : ¬ I.member P31 566)
    (p126x249 : I.member P126 249)
    (p126x376 : I.member P126 376)
    (p126x0 : I.member P126 0)
    (p126x22 : I.member P126 22)
    (p126x747 : I.member P126 747)
    (p126x15 : I.member P126 15)
    (p127x23 : I.member P127 23)
    (p127x15 : I.member P127 15)
    (p127x743 : I.member P127 743)
    (e127x2 : ¬ I.member P127 2)
    : D 114 ≠ 1426 := by
  intro assumed
  have other := otherAxes I D C E 0 114 1321 114 1288 1321 1426 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) assumed
  have j1 : I.member P1 1748 := closedJoin I D C P1 123 1862 1748 1288 1426 (by decide) p1x123 p1x1862 (by decide) other.1 (by decide)
  have j2 : I.member P31 1301 := closedJoin I D C P31 16 121 1301 114 1426 (by decide) p31x16 p31x121 (by decide) assumed (by decide)
  have j3 : I.member P127 832 := closedJoin I D C P127 249 354 832 114 1426 (by decide) p127x249 p127x354 (by decide) assumed (by decide)
  have line4 := commonLine I D E P1 P31 1298 3 1864 1748 1698 1301 0 127 566
    p1x3 p1x1864 j1 p1x1698 j2 p31x0 p31x127 e31x566 (by decide) (by decide) (by decide) (by decide)
  have derived5 : D 127 = 1425 := by
    have h := (E.sums 1301 0 127 line4).2.1
    have a : pairAxis (0 : Fin 2187).val (127 : Fin 2187).val = 127 := by decide
    have b : tripleSum (1301 : Fin 2187).val (0 : Fin 2187).val (127 : Fin 2187).val = 1425 := by decide
    simpa only [a, b] using h
  have j8 : I.member P126 812 := closedJoin I D C P126 249 376 812 127 1425 (by decide) p126x249 p126x376 (by decide) derived5 (by decide)
  have line9 := commonLine I D E P126 P127 23 0 22 747 15 23 15 743 2
    p126x0 p126x22 p126x747 p126x15 p127x23 p127x15 p127x743 e127x2 (by decide) (by decide) (by decide) (by decide)
  have line10 := commonLine I D E P126 P127 23 0 22 812 15 23 15 832 2
    p126x0 p126x22 j8 p126x15 p127x23 p127x15 j3 e127x2 (by decide) (by decide) (by decide) (by decide)
  have derived11 : D 17 = 742 := by
    have h := (E.sums 23 15 743 line9).1
    have a : pairAxis (23 : Fin 2187).val (15 : Fin 2187).val = 17 := by decide
    have b : tripleSum (23 : Fin 2187).val (15 : Fin 2187).val (743 : Fin 2187).val = 742 := by decide
    simpa only [a, b] using h
  have derived12 : D 17 = 831 := by
    have h := (E.sums 23 15 832 line10).1
    have a : pairAxis (23 : Fin 2187).val (15 : Fin 2187).val = 17 := by decide
    have b : tripleSum (23 : Fin 2187).val (15 : Fin 2187).val (832 : Fin 2187).val = 831 := by decide
    simpa only [a, b] using h
  exact (by decide : (742 : Nat) ≠ 831) (derived11.symm.trans derived12)

end PlaneTranslateCertificate.NativeMark
