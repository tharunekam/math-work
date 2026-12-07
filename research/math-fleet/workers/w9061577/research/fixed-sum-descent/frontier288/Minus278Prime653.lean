import Mathlib

namespace W9061577.Minus278Prime653

abbrev K := ZMod 653

def f (s : K) : K := (((570*s+240)*s+273)*s+580)*s+498

theorem primitive_and_rank :
    (2:K)^652=1 ∧ (2:K)^326 ≠ 1 ∧ (2:K)^4 ≠ 1 ∧
    (85:K)^4=2^88 ∧ (604:K)^4=2^60 ∧
    (575:K)^4=2^428 ∧ (514:K)^4=2^248 ∧
    (22*62-15*107 : ZMod 163) = 85 := by decide +kernel

theorem character_on_generators :
    ((85:K)^4 * 575^3)^4 = (449^20 : K)^4 ∧
    ((604:K)^4 * 514^3)^4 = (358^20 : K)^4 ∧
    ((375:K)^4 * 87^3)^4 = 31*(508^20 : K)^4 := by decide +kernel

theorem finite_chart : ∀ s : K, f s ≠ 0 →
    (f s)^13*(83*s-4)^16*(83*s-430)^12 ≠ 31*(83*s-640)^80 := by
  unfold f
  decide +kernel

theorem infinity_chart :
    (570:K)^13 * 83^16 * 83^12 ≠ 31 * 83^80 := by decide +kernel

end W9061577.Minus278Prime653
