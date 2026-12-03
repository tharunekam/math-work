# API audit for the new arithmetic tail

The proposed compilation pin remains Lean `v4.33.1`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. No local compiler is available.
This audit consulted official generated Lean/Mathlib API documentation and
same-project source. No dependency repository was checked out or fetched.
The generated documentation is current documentation, not proof that the
candidate elaborates at the exact compilation pin.

The new tail uses these documented interfaces:

| API | Role | Official documentation |
| --- | --- | --- |
| `ArithmeticFunction.moebius` | Integer Möbius arithmetic function | [Moebius](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html#ArithmeticFunction.moebius) |
| `ArithmeticFunction.moebius_apply_prime` | Value is minus one at a prime | [Moebius](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html#ArithmeticFunction.moebius_apply_prime) |
| `ArithmeticFunction.isMultiplicative_moebius` | Multiplicativity on coprime arguments | [Moebius](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html#ArithmeticFunction.isMultiplicative_moebius) |
| `ArithmeticFunction.IsMultiplicative.map_mul_of_coprime` | Evaluate at a coprime product; takes a gcd-equals-one proof | [Defs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Defs.html#ArithmeticFunction.IsMultiplicative.map_mul_of_coprime) |
| `ArithmeticFunction.moebius_eq_zero_of_not_squarefree` | Vanish at a nonsquarefree argument | [Moebius](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html#ArithmeticFunction.moebius_eq_zero_of_not_squarefree) |
| `Nat.squarefree_iff_prime_squarefree` | Excludes every prime square from a squarefree natural | [Squarefree](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Squarefree.html#Nat.squarefree_iff_prime_squarefree) |
| `Nat.Prime.coprime_iff_not_dvd` | Turn prime nondivisibility into coprimality | [Prime Defs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Prime/Defs.html#Nat.Prime.coprime_iff_not_dvd) |
| `Nat.Coprime.dvd_mul_left` | Remove a coprime factor from a divisibility equivalence | [GCD Basic](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/GCD/Basic.html#Nat.Coprime.dvd_mul_left) |
| `Nat.Coprime.coprime_div_right` | Coprimality descends to an exact quotient | [Coprime](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Coprime.html#Nat.Coprime.coprime_div_right) |
| `Nat.Coprime.pow_left` | Coprimality survives squaring the prime | [Coprime](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Coprime.html#Nat.Coprime.pow_left) |
| `Nat.Coprime.dvd_of_dvd_mul_left` | Transfer the prime square to the quotient factor | [Coprime](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Coprime.html#Nat.Coprime.dvd_of_dvd_mul_left) |
| `Nat.div_eq_of_eq_mul_right` | Exact natural quotient from a positive divisor and factorization | [Div Basic](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Div/Basic.html#Nat.div_eq_of_eq_mul_right) |

`Nat.mul_div_cancel'` and `Finset.nonempty_iff_ne_empty` are also used by the
unchanged accepted w03 sources. The new candidate uses explicit proof terms for
the crucial quotient, coprimality, and Möbius steps. Arithmetic automation is
limited to polynomial rearrangement and the contradiction `n=0, n>=5`.

The source/guard static screen and exact dependency-body comparison are
preparation checks only. The new source still requires an actual compiler exit
zero and six complete source/guard axiom reports for the three new declarations.
