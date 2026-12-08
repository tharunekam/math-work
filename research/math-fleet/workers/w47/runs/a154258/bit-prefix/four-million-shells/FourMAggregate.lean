module

prelude
public import FourMBasis
public import FourMTrial00
public import FourMTrial01
public import FourMTrial02
public import FourMTrial03
public import FourMTrial04
public import FourMTrial05
public import FourMTrial06
public import FourMTrial07
public import FourMTrial08
public import FourMTrial09
public import FourMTrial10
public import FourMTrial11
public import FourMTrial12
public import FourMTrial13
public import FourMTrial14
public import FourMTrial15
public import FourMTrial16
public import FourMTrial17
public import FourMTrial18
public import FourMTrial19
public import FourMTrial20
public import FourMTrial21
public import FourMTrial22
public import FourMTrial23
public import FourMTrial24
public import FourMTrial25
public import FourMTrial26
public import FourMTrial27
public import FourMTrial28
public import FourMTrial29
public import FourMTrial30
public import FourMTrial31
public import FourMTrial32
public import FourMTrial33
public import FourMTrial34
public import FourMTrial35
public import FourMTrial36
public import FourMTrial37

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem tests : allDivisors.all (geometricTest P 4004000) = true := by
  have link : allDivisors = (((((group0 ++ group1) ++ (group2 ++ group3)) ++ ((group4 ++ group5) ++ (group6 ++ (group7 ++ group8)))) ++ (((group9 ++ group10) ++ (group11 ++ (group12 ++ group13))) ++ ((group14 ++ group15) ++ (group16 ++ (group17 ++ group18))))) ++ ((((group19 ++ group20) ++ (group21 ++ group22)) ++ ((group23 ++ group24) ++ (group25 ++ (group26 ++ group27)))) ++ (((group28 ++ group29) ++ (group30 ++ (group31 ++ group32))) ++ ((group33 ++ group34) ++ (group35 ++ (group36 ++ group37)))))) := by rfl
  rw [link]
  exact (combine (f := geometricTest P 4004000) (l := ((((group0 ++ group1) ++ (group2 ++ group3)) ++ ((group4 ++ group5) ++ (group6 ++ (group7 ++ group8)))) ++ (((group9 ++ group10) ++ (group11 ++ (group12 ++ group13))) ++ ((group14 ++ group15) ++ (group16 ++ (group17 ++ group18)))))) (r := ((((group19 ++ group20) ++ (group21 ++ group22)) ++ ((group23 ++ group24) ++ (group25 ++ (group26 ++ group27)))) ++ (((group28 ++ group29) ++ (group30 ++ (group31 ++ group32))) ++ ((group33 ++ group34) ++ (group35 ++ (group36 ++ group37)))))) (combine (f := geometricTest P 4004000) (l := (((group0 ++ group1) ++ (group2 ++ group3)) ++ ((group4 ++ group5) ++ (group6 ++ (group7 ++ group8))))) (r := (((group9 ++ group10) ++ (group11 ++ (group12 ++ group13))) ++ ((group14 ++ group15) ++ (group16 ++ (group17 ++ group18))))) (combine (f := geometricTest P 4004000) (l := ((group0 ++ group1) ++ (group2 ++ group3))) (r := ((group4 ++ group5) ++ (group6 ++ (group7 ++ group8)))) (combine (f := geometricTest P 4004000) (l := (group0 ++ group1)) (r := (group2 ++ group3)) (combine (f := geometricTest P 4004000) (l := group0) (r := group1) verified0 verified1) (combine (f := geometricTest P 4004000) (l := group2) (r := group3) verified2 verified3)) (combine (f := geometricTest P 4004000) (l := (group4 ++ group5)) (r := (group6 ++ (group7 ++ group8))) (combine (f := geometricTest P 4004000) (l := group4) (r := group5) verified4 verified5) (combine (f := geometricTest P 4004000) (l := group6) (r := (group7 ++ group8)) verified6 (combine (f := geometricTest P 4004000) (l := group7) (r := group8) verified7 verified8)))) (combine (f := geometricTest P 4004000) (l := ((group9 ++ group10) ++ (group11 ++ (group12 ++ group13)))) (r := ((group14 ++ group15) ++ (group16 ++ (group17 ++ group18)))) (combine (f := geometricTest P 4004000) (l := (group9 ++ group10)) (r := (group11 ++ (group12 ++ group13))) (combine (f := geometricTest P 4004000) (l := group9) (r := group10) verified9 verified10) (combine (f := geometricTest P 4004000) (l := group11) (r := (group12 ++ group13)) verified11 (combine (f := geometricTest P 4004000) (l := group12) (r := group13) verified12 verified13))) (combine (f := geometricTest P 4004000) (l := (group14 ++ group15)) (r := (group16 ++ (group17 ++ group18))) (combine (f := geometricTest P 4004000) (l := group14) (r := group15) verified14 verified15) (combine (f := geometricTest P 4004000) (l := group16) (r := (group17 ++ group18)) verified16 (combine (f := geometricTest P 4004000) (l := group17) (r := group18) verified17 verified18))))) (combine (f := geometricTest P 4004000) (l := (((group19 ++ group20) ++ (group21 ++ group22)) ++ ((group23 ++ group24) ++ (group25 ++ (group26 ++ group27))))) (r := (((group28 ++ group29) ++ (group30 ++ (group31 ++ group32))) ++ ((group33 ++ group34) ++ (group35 ++ (group36 ++ group37))))) (combine (f := geometricTest P 4004000) (l := ((group19 ++ group20) ++ (group21 ++ group22))) (r := ((group23 ++ group24) ++ (group25 ++ (group26 ++ group27)))) (combine (f := geometricTest P 4004000) (l := (group19 ++ group20)) (r := (group21 ++ group22)) (combine (f := geometricTest P 4004000) (l := group19) (r := group20) verified19 verified20) (combine (f := geometricTest P 4004000) (l := group21) (r := group22) verified21 verified22)) (combine (f := geometricTest P 4004000) (l := (group23 ++ group24)) (r := (group25 ++ (group26 ++ group27))) (combine (f := geometricTest P 4004000) (l := group23) (r := group24) verified23 verified24) (combine (f := geometricTest P 4004000) (l := group25) (r := (group26 ++ group27)) verified25 (combine (f := geometricTest P 4004000) (l := group26) (r := group27) verified26 verified27)))) (combine (f := geometricTest P 4004000) (l := ((group28 ++ group29) ++ (group30 ++ (group31 ++ group32)))) (r := ((group33 ++ group34) ++ (group35 ++ (group36 ++ group37)))) (combine (f := geometricTest P 4004000) (l := (group28 ++ group29)) (r := (group30 ++ (group31 ++ group32))) (combine (f := geometricTest P 4004000) (l := group28) (r := group29) verified28 verified29) (combine (f := geometricTest P 4004000) (l := group30) (r := (group31 ++ group32)) verified30 (combine (f := geometricTest P 4004000) (l := group31) (r := group32) verified31 verified32))) (combine (f := geometricTest P 4004000) (l := (group33 ++ group34)) (r := (group35 ++ (group36 ++ group37))) (combine (f := geometricTest P 4004000) (l := group33) (r := group34) verified33 verified34) (combine (f := geometricTest P 4004000) (l := group35) (r := (group36 ++ group37)) verified35 (combine (f := geometricTest P 4004000) (l := group36) (r := group37) verified36 verified37))))))

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.tests
