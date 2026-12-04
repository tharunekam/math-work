import Mathlib.Data.Nat.Choose.Basic

namespace BinomialCertificate

theorem choose_1000000000123_3 : Nat.choose 1000000000123 3 = 166666666727666666674108500000302621 :=
  (Nat.choose_eq_descFactorial_div_factorial 1000000000123 3).trans rfl

theorem choose_1000000000123_5 : Nat.choose 1000000000123 5 = 8333333338375000001220041666814281625008929789950216071394 :=
  (Nat.choose_eq_descFactorial_div_factorial 1000000000123 5).trans rfl

theorem choose_1000000000123_7 : Nat.choose 1000000000123 7 = 198412698579365079425076587313585634922074520644746489146361287177562921025753942 :=
  (Nat.choose_eq_descFactorial_div_factorial 1000000000123 7).trans rfl

theorem choose_2_5 : Nat.choose 2 5 = 0 :=
  (Nat.choose_eq_descFactorial_div_factorial 2 5).trans rfl

theorem choose_0_0 : Nat.choose 0 0 = 1 :=
  (Nat.choose_eq_descFactorial_div_factorial 0 0).trans rfl

end BinomialCertificate

#print axioms _root_.BinomialCertificate.choose_1000000000123_3
#print axioms _root_.BinomialCertificate.choose_1000000000123_5
#print axioms _root_.BinomialCertificate.choose_1000000000123_7
#print axioms _root_.BinomialCertificate.choose_2_5
#print axioms _root_.BinomialCertificate.choose_0_0
