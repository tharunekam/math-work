import PlanarBits
namespace W386Planar

private def xTable0 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then 1 else 2)) else (if a.val < 5 then (if a.val < 4 then 3 else 4) else (if a.val < 6 then 5 else 6))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 7 else 8) else (if a.val < 10 then 9 else 10)) else (if a.val < 13 then (if a.val < 12 then 11 else 12) else (if a.val < 14 then 13 else 14))))

private def xTable1 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then -17170355 else (if a.val < 2 then -17160190 else -17150585)) else (if a.val < 5 then (if a.val < 4 then -17141040 else -16577315) else (if a.val < 6 then -16568410 else -16558975))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then -16558945 else -16549400) else (if a.val < 10 then -16549370 else -16539825)) else (if a.val < 13 then (if a.val < 12 then -16529380 else -16519915) else (if a.val < 14 then -16510370 else 0))))

private def xTable2 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then -34353335 else (if a.val < 2 then -34345630 else -34339045)) else (if a.val < 5 then (if a.val < 4 then -34332580 else -33231575) else (if a.val < 6 then -33224990 else -33218525))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then -33217755 else -33212570) else (if a.val < 10 then -33210260 else -33206265)) else (if a.val < 13 then (if a.val < 12 then -33203955 else -33199800) else (if a.val < 14 then -33197490 else 0))))

private def xTable3 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then -17173535 else (if a.val < 2 then -17166550 else -17160125)) else (if a.val < 5 then (if a.val < 4 then -17153760 else -16593215) else (if a.val < 6 then -16587595 else -16587490))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then -16581205 else -16581170) else (if a.val < 10 then -16574840 else -16574805)) else (if a.val < 13 then (if a.val < 12 then -16567540 else -16561255) else (if a.val < 14 then -16554890 else 0))))

private def xTable4 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then -39108710 else (if a.val < 2 then -38693205 else -38277820)) else (if a.val < 5 then (if a.val < 4 then -37860475 else -37444970) else (if a.val < 6 then -37029305 else -36575560))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then -36160055 else -36020460) else (if a.val < 10 then -35744390 else -35604955)) else (if a.val < 13 then (if a.val < 12 then -35327605 else -35189570) else (if a.val < 14 then -34775305 else 0))))

private def xTable5 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then 34775305 else 35189570)) else (if a.val < 5 then (if a.val < 4 then 35327605 else 35604955) else (if a.val < 6 then 35744390 else 36020460))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 36160055 else 36575560) else (if a.val < 10 then 37029305 else 37444970)) else (if a.val < 13 then (if a.val < 12 then 37860475 else 38277820) else (if a.val < 14 then 38693205 else 39108710))))

private def xTable6 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then 16554890 else 16561255)) else (if a.val < 5 then (if a.val < 4 then 16567540 else 16574805) else (if a.val < 6 then 16574840 else 16581170))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 16581205 else 16587490) else (if a.val < 10 then 16587595 else 16593215)) else (if a.val < 13 then (if a.val < 12 then 17153760 else 17160125) else (if a.val < 14 then 17166550 else 17173535))))

/-- The x-coordinate in the indexed realization. -/
def x (i : Model) (a : Point) : Int :=
  (if i.val < 24 then xTable0 a else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then xTable0 a else (if i.val < 26 then xTable0 a else xTable1 a)) else xTable0 a) else (if i.val < 33 then (if i.val < 31 then xTable2 a else (if i.val < 32 then xTable2 a else xTable3 a)) else (if i.val < 34 then xTable3 a else xTable0 a))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then xTable0 a else (if i.val < 38 then xTable4 a else xTable0 a)) else xTable0 a) else (if i.val < 45 then (if i.val < 43 then xTable5 a else xTable0 a) else (if i.val < 46 then xTable0 a else xTable6 a)))))

private def yTable0 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then 8589945 else 8590260)) else (if a.val < 5 then (if a.val < 4 then 8590295 else 8590290) else (if a.val < 6 then 8867385 else 8867070))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 8867035 else 8867030) else (if a.val < 10 then 8857475 else 8857440)) else (if a.val < 13 then (if a.val < 12 then 8857435 else 8856980) else (if a.val < 14 then 8857015 else 8857010))))

private def yTable1 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then -315 else -350)) else (if a.val < 5 then (if a.val < 4 then -355 else -2470900) else (if a.val < 6 then -2470935 else -2470940))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then -2471395 else -2471360) else (if a.val < 10 then -2471365 else -2551060)) else (if a.val < 13 then (if a.val < 12 then -2547595 else -2547280) else (if a.val < 14 then -2547245 else -2547250))))

private def yTable2 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then 35 else 30)) else (if a.val < 5 then (if a.val < 4 then 485 else 450) else (if a.val < 6 then 445 else -79250))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then -75785 else -75470) else (if a.val < 10 then -75435 else -75440)) else (if a.val < 13 then (if a.val < 12 then 2395105 else 2394790) else (if a.val < 14 then 2394755 else 2394750))))

private def yTable3 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then 35 else 30)) else (if a.val < 5 then (if a.val < 4 then 485 else 450) else (if a.val < 6 then 445 else 10000))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 9685 else 9650) else (if a.val < 10 then 9645 else -286560)) else (if a.val < 13 then (if a.val < 12 then -283095 else -282780) else (if a.val < 14 then -282745 else -282750))))

private def yTable4 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then 8589945 else 8590260)) else (if a.val < 5 then (if a.val < 4 then 8590295 else 8590290) else (if a.val < 6 then 8867385 else 8867070))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 8867035 else 8867030) else (if a.val < 10 then 8857475 else 8857510)) else (if a.val < 13 then (if a.val < 12 then 8857505 else 8857960) else (if a.val < 14 then 8857925 else 8857920))))

private def yTable5 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then -315 else -350)) else (if a.val < 5 then (if a.val < 4 then -355 else -6813070) else (if a.val < 6 then -6593305 else -6593270))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then -6593275 else -6592820) else (if a.val < 10 then -6592855 else -6592860)) else (if a.val < 13 then (if a.val < 12 then -6602415 else -6602100) else (if a.val < 14 then -6602065 else -6602070))))

private def yTable6 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 1 else (if a.val < 2 then 2 else 3)) else (if a.val < 5 then (if a.val < 4 then 4 else 5) else (if a.val < 6 then 6 else 9))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 7 else 8) else (if a.val < 10 then 10 else 11)) else (if a.val < 13 then (if a.val < 12 then 12 else 13) else (if a.val < 14 then 14 else 0))))

private def yTable7 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 1 else (if a.val < 2 then 2 else 3)) else (if a.val < 5 then (if a.val < 4 then 4 else 9) else (if a.val < 6 then 10 else 11))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 5 else 6) else (if a.val < 10 then 12 else 7)) else (if a.val < 13 then (if a.val < 12 then 13 else 8) else (if a.val < 14 then 14 else 0))))

private def yTable8 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 1 else (if a.val < 2 then 2 else 3)) else (if a.val < 5 then (if a.val < 4 then 4 else 5) else (if a.val < 6 then 9 else 6))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 7 else 10) else (if a.val < 10 then 8 else 11)) else (if a.val < 13 then (if a.val < 12 then 12 else 13) else (if a.val < 14 then 14 else 0))))

private def yTable9 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then -14 else (if a.val < 2 then -13 else -12)) else (if a.val < 5 then (if a.val < 4 then -11 else -10) else (if a.val < 6 then -9 else -8))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then -7 else -4) else (if a.val < 10 then -6 else -3)) else (if a.val < 13 then (if a.val < 12 then -5 else -2) else (if a.val < 14 then -1 else 0))))

private def yTable10 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then 315 else 350)) else (if a.val < 5 then (if a.val < 4 then 345 else 277440) else (if a.val < 6 then 277405 else 277400))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 276945 else 276980) else (if a.val < 10 then 276975 else 286530)) else (if a.val < 13 then (if a.val < 12 then 286215 else 286180) else (if a.val < 14 then 286175 else -8303770))))

private def yTable11 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then -1 else -2)) else (if a.val < 5 then (if a.val < 4 then -5 else -3) else (if a.val < 6 then -6 else -4))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then -7 else -8) else (if a.val < 10 then -9 else -10)) else (if a.val < 13 then (if a.val < 12 then -11 else -12) else (if a.val < 14 then -13 else -14))))

private def yTable12 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then -35 else -40)) else (if a.val < 5 then (if a.val < 4 then -495 else -460) else (if a.val < 6 then -465 else 9090))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 8775 else 8740) else (if a.val < 10 then 8735 else -287470)) else (if a.val < 13 then (if a.val < 12 then -284005 else -283690) else (if a.val < 14 then -283655 else -283660))))

private def yTable13 (a : Point) : Int :=
  (if a.val < 7 then (if a.val < 3 then (if a.val < 1 then 0 else (if a.val < 2 then 14 else 13)) else (if a.val < 5 then (if a.val < 4 then 12 else 11) else (if a.val < 6 then 8 else 10))) else (if a.val < 11 then (if a.val < 9 then (if a.val < 8 then 7 else 6) else (if a.val < 10 then 9 else 5)) else (if a.val < 13 then (if a.val < 12 then 4 else 3) else (if a.val < 14 then 2 else 1))))

/-- The y-coordinate in the indexed realization. -/
def y (i : Model) (a : Point) : Int :=
  (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then yTable0 a else (if i.val < 9 then (if i.val < 7 then yTable1 a else (if i.val < 8 then yTable2 a else yTable3 a)) else yTable3 a)) else (if i.val < 18 then (if i.val < 15 then yTable3 a else (if i.val < 16 then yTable3 a else yTable4 a)) else (if i.val < 21 then yTable4 a else (if i.val < 22 then yTable4 a else yTable5 a)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then yTable5 a else (if i.val < 26 then yTable5 a else yTable6 a)) else yTable3 a) else (if i.val < 33 then (if i.val < 31 then yTable7 a else (if i.val < 32 then yTable7 a else yTable8 a)) else (if i.val < 34 then yTable8 a else yTable4 a))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then yTable4 a else (if i.val < 38 then yTable9 a else yTable10 a)) else yTable10 a) else (if i.val < 45 then (if i.val < 43 then yTable11 a else yTable12 a) else (if i.val < 46 then yTable12 a else yTable13 a)))))

/-- Signed doubled area of the ordered triangle. -/
def area (i : Model) (a b c : Point) : Int :=
  (x i b - x i a) * (y i c - y i a) -
  (x i c - x i a) * (y i b - y i a)

def CoordinateSigns (i : Model) : Prop :=
  ∀ a b : Point, a < b → ∀ c : Point, b < c →
    area i a b c ≠ 0 ∧ model i a b c = decide (0 < area i a b c)

end W386Planar
