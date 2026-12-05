module

prelude
public import TwoMBasis
public import TwoMTrial00
public import TwoMTrial01
public import TwoMTrial02
public import TwoMTrial03
public import TwoMTrial04
public import TwoMTrial05
public import TwoMTrial06
public import TwoMTrial07
public import TwoMTrial08
public import TwoMTrial09
public import TwoMTrial10
public import TwoMTrial11
public import TwoMTrial12
public import TwoMTrial13
public import TwoMTrial14
public import TwoMTrial15
public import TwoMTrial16
public import TwoMTrial17
public import TwoMTrial18
public import TwoMTrial19
public import TwoMTrial20
public import TwoMTrial21
public import TwoMTrial22
public import TwoMTrial23
public import TwoMTrial24
public import TwoMTrial25
public import TwoMTrial26
public import TwoMTrial27

@[expose] public section
namespace A154258.Bits.Cert2000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem tests : allDivisors.all (geometricTest P 2000000) = true := by
  have link : allDivisors = ((((group0 ++ (group1 ++ group2)) ++ ((group3 ++ group4) ++ (group5 ++ group6))) ++ ((group7 ++ (group8 ++ group9)) ++ ((group10 ++ group11) ++ (group12 ++ group13)))) ++ (((group14 ++ (group15 ++ group16)) ++ ((group17 ++ group18) ++ (group19 ++ group20))) ++ ((group21 ++ (group22 ++ group23)) ++ ((group24 ++ group25) ++ (group26 ++ group27))))) := by rfl
  rw [link]
  exact (combine (f := geometricTest P 2000000) (l := (((group0 ++ (group1 ++ group2)) ++ ((group3 ++ group4) ++ (group5 ++ group6))) ++ ((group7 ++ (group8 ++ group9)) ++ ((group10 ++ group11) ++ (group12 ++ group13))))) (r := (((group14 ++ (group15 ++ group16)) ++ ((group17 ++ group18) ++ (group19 ++ group20))) ++ ((group21 ++ (group22 ++ group23)) ++ ((group24 ++ group25) ++ (group26 ++ group27))))) (combine (f := geometricTest P 2000000) (l := ((group0 ++ (group1 ++ group2)) ++ ((group3 ++ group4) ++ (group5 ++ group6)))) (r := ((group7 ++ (group8 ++ group9)) ++ ((group10 ++ group11) ++ (group12 ++ group13)))) (combine (f := geometricTest P 2000000) (l := (group0 ++ (group1 ++ group2))) (r := ((group3 ++ group4) ++ (group5 ++ group6))) (combine (f := geometricTest P 2000000) (l := group0) (r := (group1 ++ group2)) verified0 (combine (f := geometricTest P 2000000) (l := group1) (r := group2) verified1 verified2)) (combine (f := geometricTest P 2000000) (l := (group3 ++ group4)) (r := (group5 ++ group6)) (combine (f := geometricTest P 2000000) (l := group3) (r := group4) verified3 verified4) (combine (f := geometricTest P 2000000) (l := group5) (r := group6) verified5 verified6))) (combine (f := geometricTest P 2000000) (l := (group7 ++ (group8 ++ group9))) (r := ((group10 ++ group11) ++ (group12 ++ group13))) (combine (f := geometricTest P 2000000) (l := group7) (r := (group8 ++ group9)) verified7 (combine (f := geometricTest P 2000000) (l := group8) (r := group9) verified8 verified9)) (combine (f := geometricTest P 2000000) (l := (group10 ++ group11)) (r := (group12 ++ group13)) (combine (f := geometricTest P 2000000) (l := group10) (r := group11) verified10 verified11) (combine (f := geometricTest P 2000000) (l := group12) (r := group13) verified12 verified13)))) (combine (f := geometricTest P 2000000) (l := ((group14 ++ (group15 ++ group16)) ++ ((group17 ++ group18) ++ (group19 ++ group20)))) (r := ((group21 ++ (group22 ++ group23)) ++ ((group24 ++ group25) ++ (group26 ++ group27)))) (combine (f := geometricTest P 2000000) (l := (group14 ++ (group15 ++ group16))) (r := ((group17 ++ group18) ++ (group19 ++ group20))) (combine (f := geometricTest P 2000000) (l := group14) (r := (group15 ++ group16)) verified14 (combine (f := geometricTest P 2000000) (l := group15) (r := group16) verified15 verified16)) (combine (f := geometricTest P 2000000) (l := (group17 ++ group18)) (r := (group19 ++ group20)) (combine (f := geometricTest P 2000000) (l := group17) (r := group18) verified17 verified18) (combine (f := geometricTest P 2000000) (l := group19) (r := group20) verified19 verified20))) (combine (f := geometricTest P 2000000) (l := (group21 ++ (group22 ++ group23))) (r := ((group24 ++ group25) ++ (group26 ++ group27))) (combine (f := geometricTest P 2000000) (l := group21) (r := (group22 ++ group23)) verified21 (combine (f := geometricTest P 2000000) (l := group22) (r := group23) verified22 verified23)) (combine (f := geometricTest P 2000000) (l := (group24 ++ group25)) (r := (group26 ++ group27)) (combine (f := geometricTest P 2000000) (l := group24) (r := group25) verified24 verified25) (combine (f := geometricTest P 2000000) (l := group26) (r := group27) verified26 verified27)))))

end A154258.Bits.Cert2000000.Basis

#print axioms A154258.Bits.Cert2000000.Basis.tests
