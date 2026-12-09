import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Prime.Defs

/-!
# A finite cyclic digit-difference calculation for A087597

The 22 digits of the repeating decimal of $r/1089$, including its
leading zeroes, are the padded digits of $r(10^{22}-1)/1089$.
The digit differences in this file include the cyclic wrap-around edge.
These finite assertions are used in a separate polynomial-denominator argument.
-/

namespace A087597Period22

def periodWord (r : Fin 1089) : Nat :=
  r.val * (10^22 - 1) / 1089

def digit (word : Nat) (i : Fin 22) : Nat :=
  (word / 10^i.val) % 10

def cyclicNumerator (r : Fin 1089) : Nat :=
  let w := periodWord r
  ((List.finRange 22).map (fun i =>
    Nat.dist (digit w i) (digit w ⟨(i.val + 1) % 22, Nat.mod_lt _ (by decide)⟩) *
      10^i.val)).sum

theorem modulus_divides_period : (10^22 - 1 : Nat) % 1089 = 0 := by
  decide +kernel

theorem prime_21649 : Nat.Prime 21649 := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide, ?_⟩
  intro m hm hmax
  have hs : Nat.sqrt 21649 = 147 := by decide +kernel
  rw [hs] at hmax
  have trial : ∀ k : Fin 148, 2 ≤ k.val → ¬ k.val ∣ 21649 := by
    decide +kernel
  exact trial ⟨m, Nat.lt_succ_of_le hmax⟩ hm

theorem prime_divides_period_once :
    (10^22 - 1 : Nat) % 21649 = 0 ∧
    (10^22 - 1 : Nat) % (21649^2) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cyclicNumerator_nonzero :
    ∀ r : Fin 1089, r.val % 11 ≠ 0 → cyclicNumerator r % 21649 ≠ 0 := by
  decide +kernel

#print axioms modulus_divides_period
#print axioms prime_21649
#print axioms prime_divides_period_once
#print axioms cyclicNumerator_nonzero

end A087597Period22
