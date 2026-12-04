# Independent review of the mod-17 prime cofactor theorem

**The conditional theorem and its strict compiler receipt pass review.**

| Artifact | SHA-256 |
| --- | --- |
| `analysis/Mod17BranchPrime.lean` | `f16dc96b0c66751fdacbf636590340b40afb389854ef97ed437a14e0b5cda3af` |
| Compiler receipt | `1fb5c530706abe7fc07f50e10da03e3cbd55d945b6412cf4bd556bbea5448db9` |
| Copied prior divisor-pair theorem, including its terminating newline | `54c5b23216a5d8e6767daad6c8c17dc36dad73bca058aca01ed854690f6e172a` |

I compared the copied theorem directly with upstream Git blob
`619f34e412ed0e90e4150fc5df614430fd672e63`. The bodies agree byte for
byte. I also matched the current source hash, receipt, and its embedded
stdout and stderr against the adjacent files. The receipt records a strict
Lean 4.33.1 check on the pinned dependencies with exit 0 in 81.54 seconds.
All three printed axiom closures contain only `propext`, `Classical.choice`,
and `Quot.sound`.

The final theorem assumes `75168930 < n`, `360360 ∣ n`, and all divisor
budgets at positive shifts strictly below n. Among residues modulo 17,
the thirteen prior offset filters remove eleven distinct residues. The
remaining residues are 0, 11, 13, 14, 15, and 16. Each nonzero residue
forces the stated quotient q to be prime and coprime to its base a.

| n mod 17 | k | a | Budget k+2 | 3 tau(a) | Minimum of 2 tau(ap) over prime p dividing a |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 28 | 476 | 30 | 36 | 32 |
| 13 | 30 | 510 | 32 | 48 | 48 |
| 14 | 14 | 238 | 16 | 24 | 24 |
| 15 | 15 | 255 | 17 | 24 | 24 |
| 16 | 16 | 136 | 18 | 24 | 20 |

I independently recomputed the table and all repeated-factor size checks.
The largest value of `(a*p)^2+k` is exactly 75,168,930 for a=510, p=17,
k=30. The strict hypothesis on n gives the required strict square bound
and ensures that every natural subtraction and quotient in the argument
is at a positive predecessor.

For each row, `a=17*gcd(k,360360)` divides n−k. If a prime divides both
a and q, then ap divides n−k. The complementary-divisor lower bound at
ap violates the budget by the final column. This proves coprimality.
Any proper nontrivial divisor of q supplies three distinct divisors of q.
Multiplicativity would then violate the budget by the penultimate column.
The size bound already gives q≥2. These arguments establish each asserted
prime cofactor. Residue zero remains an explicit branch. None of the
conclusions by itself proves `Good n` or produces a solution of Erdős 647.
