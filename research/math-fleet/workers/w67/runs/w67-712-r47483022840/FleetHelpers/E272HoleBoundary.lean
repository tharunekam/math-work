import Std

namespace Fleet.W67.E272HoleBoundary

theorem zeroDeficits (total nonzero zeros : Nat) (size : nonzero + zeros = 15)
    (sum : total = 6) (count : nonzero ≤ total) : 9 ≤ zeros := by omega

theorem eligibleDeletions (zeros bad good : Nat) (many : 9 ≤ zeros)
    (partition : good + bad = zeros) (atMostOne : bad ≤ 1) : 8 ≤ good := by omega

theorem lowHoleContradiction (h good : Int) (atLeastEight : 8 ≤ good)
    (sumHoleDegrees : 3*h ≤ 15*(h-15)+6-3*good) (low : h ≤ 20) : False := by omega

theorem mixedFifteen (e h : Int) (ordinary : e ≤ 272) (signedBound : e-h ≤ 253)
    (highHole : e = 272 → 21 ≤ h) : 3*e-h ≤ 795 := by
  by_cases he : e = 272
  · have hh := highHole he
    omega
  · omega

theorem sixteenTransfer (e h : Int) (deletion : 13*(3*e-h) ≤ 16*795) :
    3*e-h ≤ 978 := by omega

theorem holesAt334 (h : Int) (mixed : 3*334-h ≤ 978) : 24 ≤ h := by omega

theorem atLeastTenTies (slack positive zeros : Nat) (sum : slack = 16*795-13*978)
    (count : positive ≤ slack) (size : positive + zeros = 16) : 10 ≤ zeros := by omega

theorem markedSevenContradiction (e : Int) (size : e = 272)
    (deletions : 12*e ≤ 8*218+7*217) : False := by omega

theorem unrestrictedRowBound (s g b t u : Int) (sZero : s=0)
    (formula : t=5*b-19-u+s-2*g) (hi : t ≤ 5-u)
    (glo : 0 ≤ g) : b ≤ 4+g := by omega

theorem oneSpecialTuran (regularDeficits : Int) (total : regularDeficits=30)
    (turan : 40 ≤ regularDeficits) : False := by omega

theorem twoSpecialDeficit (q : Int) (turan : 35 ≤ 21+(15-q)) : q ≤ 1 := by omega

end Fleet.W67.E272HoleBoundary
