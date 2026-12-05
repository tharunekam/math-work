module

prelude
public import BasisSmall
public import TrialGroup00
public import TrialGroup01
public import TrialGroup02
public import TrialGroup03
public import TrialGroup04
public import TrialGroup05
public import TrialGroup06
public import TrialGroup07
public import TrialGroup08
public import TrialGroup09
public import TrialGroup10
public import TrialGroup11
public import TrialGroup12
public import TrialGroup13
public import TrialGroup14
public import TrialGroup15
public import TrialGroup16
public import TrialGroup17
public import TrialGroup18
public import TrialGroup19
public import TrialGroup20

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem tests : allDivisors.all (geometricTest P 1000000) = true := by
  have link : allDivisors = ((((group0 ++ group1) ++ (group2 ++ (group3 ++ group4))) ++ ((group5 ++ group6) ++ (group7 ++ (group8 ++ group9)))) ++ (((group10 ++ group11) ++ (group12 ++ (group13 ++ group14))) ++ ((group15 ++ (group16 ++ group17)) ++ (group18 ++ (group19 ++ group20))))) := by rfl
  rw [link]
  exact (combine (f := geometricTest P 1000000) (l := (((group0 ++ group1) ++ (group2 ++ (group3 ++ group4))) ++ ((group5 ++ group6) ++ (group7 ++ (group8 ++ group9))))) (r := (((group10 ++ group11) ++ (group12 ++ (group13 ++ group14))) ++ ((group15 ++ (group16 ++ group17)) ++ (group18 ++ (group19 ++ group20))))) (combine (f := geometricTest P 1000000) (l := ((group0 ++ group1) ++ (group2 ++ (group3 ++ group4)))) (r := ((group5 ++ group6) ++ (group7 ++ (group8 ++ group9)))) (combine (f := geometricTest P 1000000) (l := (group0 ++ group1)) (r := (group2 ++ (group3 ++ group4))) (combine (f := geometricTest P 1000000) (l := group0) (r := group1) verified0 verified1) (combine (f := geometricTest P 1000000) (l := group2) (r := (group3 ++ group4)) verified2 (combine (f := geometricTest P 1000000) (l := group3) (r := group4) verified3 verified4))) (combine (f := geometricTest P 1000000) (l := (group5 ++ group6)) (r := (group7 ++ (group8 ++ group9))) (combine (f := geometricTest P 1000000) (l := group5) (r := group6) verified5 verified6) (combine (f := geometricTest P 1000000) (l := group7) (r := (group8 ++ group9)) verified7 (combine (f := geometricTest P 1000000) (l := group8) (r := group9) verified8 verified9)))) (combine (f := geometricTest P 1000000) (l := ((group10 ++ group11) ++ (group12 ++ (group13 ++ group14)))) (r := ((group15 ++ (group16 ++ group17)) ++ (group18 ++ (group19 ++ group20)))) (combine (f := geometricTest P 1000000) (l := (group10 ++ group11)) (r := (group12 ++ (group13 ++ group14))) (combine (f := geometricTest P 1000000) (l := group10) (r := group11) verified10 verified11) (combine (f := geometricTest P 1000000) (l := group12) (r := (group13 ++ group14)) verified12 (combine (f := geometricTest P 1000000) (l := group13) (r := group14) verified13 verified14))) (combine (f := geometricTest P 1000000) (l := (group15 ++ (group16 ++ group17))) (r := (group18 ++ (group19 ++ group20))) (combine (f := geometricTest P 1000000) (l := group15) (r := (group16 ++ group17)) verified15 (combine (f := geometricTest P 1000000) (l := group16) (r := group17) verified16 verified17)) (combine (f := geometricTest P 1000000) (l := group18) (r := (group19 ++ group20)) verified18 (combine (f := geometricTest P 1000000) (l := group19) (r := group20) verified19 verified20)))))

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.tests
