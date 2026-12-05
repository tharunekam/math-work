import TwoOrdinaryRows
import Mathlib.NumberTheory.LSeries.PrimesInAP

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace A154258.TwoOrdinaryRows

private theorem cycleEven : state 1046820390 720 = state 1046820390 0 := by
  change (Nat.fib 720 % 1046820390, Nat.fib 721 % 1046820390) = (0, 1)
  rw [← Nat.fastFib_eq 720, ← Nat.fastFib_eq 721]
  decide +kernel

private theorem cycleOdd : state 461469857384874030 480 = state 461469857384874030 0 := by
  change (Nat.fib 480 % 461469857384874030, Nat.fib 481 % 461469857384874030) = (0, 1)
  rw [← Nat.fastFib_eq 480, ← Nat.fastFib_eq 481]
  decide +kernel

theorem even_three_rows_impossible (p t : Nat) (hp : p.Prime) :
    (p + Nat.fib 2 + Nat.fib t ^ 2) % 1046820390 ≠ 906572790 ∧
    (p + Nat.fib 3 + Nat.fib t ^ 2) % 1046820390 ≠ 906572790 ∧
    (p + Nat.fib 4 + Nat.fib t ^ 2) % 1046820390 ≠ 906572790 := by
  refine ⟨?_, ?_, ?_⟩
  · exact omitted (v := 1) (by decide) (by decide) [2,3,5,7,11,17,19,23,61] cycleEven
      (by decide +kernel) p t hp
  · exact omitted (v := 2) (by decide) (by decide) [2,3,5,7,11,17,19,23,61] cycleEven
      (by decide +kernel) p t hp
  · exact omitted (v := 3) (by decide) (by decide) [2,3,5,7,11,17,19,23,61] cycleEven
      (by decide +kernel) p t hp

theorem odd_three_rows_impossible (p t : Nat) (hp : p.Prime) :
    (p + Nat.fib 2 + Nat.fib t ^ 2) % 461469857384874030 ≠ 131006938924744339 ∧
    (p + Nat.fib 4 + Nat.fib t ^ 2) % 461469857384874030 ≠ 131006938924744339 ∧
    (p + Nat.fib 5 + Nat.fib t ^ 2) % 461469857384874030 ≠ 131006938924744339 := by
  refine ⟨?_, ?_, ?_⟩
  · exact omitted (v := 1) (by decide) (by decide) [2,3,5,7,11,23,31,41,47,61,1103,2161] cycleOdd
      (by decide +kernel) p t hp
  · exact omitted (v := 3) (by decide) (by decide) [2,3,5,7,11,23,31,41,47,61,1103,2161] cycleOdd
      (by decide +kernel) p t hp
  · exact omitted (v := 5) (by decide) (by decide) [2,3,5,7,11,23,31,41,47,61,1103,2161] cycleOdd
      (by decide +kernel) p t hp

private theorem genuine_at {m a r s t : Nat} (hm : 0 < m) (cop : Nat.Coprime r m)
    (hit : (r + Nat.fib s + Nat.fib t ^ 2) % m = a)
    (B : Nat) : ∃ p > B, p.Prime ∧ Odd p ∧ (p + Nat.fib s + Nat.fib t ^ 2) % m = a := by
  obtain ⟨p, big, hp, eqn⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 2) hm.ne' cop
  have large : 2 < p := lt_of_le_of_lt (le_max_right _ _) big
  have odd := hp.odd_of_ne_two (by omega)
  have mod := (eqn.add_right (Nat.fib s)).add_right (Nat.fib t ^ 2)
  exact ⟨p, lt_of_le_of_lt (le_max_left _ _) big, hp, odd, (show (p + Nat.fib s + Nat.fib t ^ 2) % m = (r + Nat.fib s + Nat.fib t ^ 2) % m from mod).trans hit⟩

theorem even_class_has_fifth (B : Nat) : ∃ p > B, p.Prime ∧ Odd p ∧
    (p + Nat.fib 5 + Nat.fib 24 ^ 2) % 1046820390 = 906572790 :=
  genuine_at (r := 850222141) (by decide) (by decide) (by decide +kernel) B

theorem odd_class_has_seventh (B : Nat) : ∃ p > B, p.Prime ∧ Odd p ∧
    (p + Nat.fib 7 + Nat.fib 5 ^ 2) % 461469857384874030 = 131006938924744339 :=
  genuine_at (r := 131006938924744301) (by decide) (by decide) (by decide +kernel) B

end A154258.TwoOrdinaryRows
#print axioms A154258.TwoOrdinaryRows.even_three_rows_impossible
#print axioms A154258.TwoOrdinaryRows.odd_three_rows_impossible
#print axioms A154258.TwoOrdinaryRows.even_class_has_fifth
#print axioms A154258.TwoOrdinaryRows.odd_class_has_seventh
