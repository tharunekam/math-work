# Next finite obligations for worker w05

All three IDs hash to worker w05 and passed the fork eligibility checks at main `8199cafd112c09a2f43041ecf0c4f6c00403bd1e` and CONTROL revision 484 (`fec2b6ecb2cebd153d3a6994751b8abc5edb2c83`). Each family has one merged reduction, R1, with a finite H1 and the remaining H2, and no merged proof anywhere in the family. No selected ID has a CONTROL record or canonical proof branch. The changed filenames of every one of the 19 open fork PRs were checked. The checks found no overlap.

All 120 numerical instances passed independent integer arithmetic against the exact statement-source blobs. These would formalize existing finite computations. The universal conjectures remain separate. The cost estimates below concern proof development and have no measured Lean timing.

| Priority | Exact catalog ID | Finite range | Native instances |
|---|---|---|---|
| 1 | `oeis-a066888.R1.H1` | 1–40 | 40 |
| 2 | `oeis-a116943.R1.H1` | 9–48 | 40 |
| 3 | `oeis-a303363.R1.H1` | 2–41 | 40 |

## 1. `oeis-a066888.R1.H1`

For each integer $1≤n≤40$, the interval $(n(n+1)/2,(n+1)(n+2)/2]$ contains a prime. [Exact H1](https://github.com/tharunekam/open-math-agents/blob/8199cafd112c09a2f43041ecf0c4f6c00403bd1e/reductions/oeis-a066888.R1.lean#L17) · [Imported sequence definition](https://github.com/tharunekam/open-math-agents/blob/8199cafd112c09a2f43041ecf0c4f6c00403bd1e/statements/oeis-a066888.lean)

Use the first prime in each interval. A single lemma using `Finset.card_pos` and `Finset.mem_filter` turns each explicit membership witness into a positive count. The 40 smallest witness primes range from 2 to 821. The largest interval endpoint is 861. Low. One membership lemma and 40 small arithmetic and primality checks.

The OEIS entry credits John W. Nicholson for the universal conjecture and links T. D. Noe’s table through 10,000. [OEIS A066888](https://oeis.org/A066888)

## 2. `oeis-a116943.R1.H1`

For each integer $9≤n≤48$, the base-5 expansion of $2^n$ has a digit 4 or a digit 3 above the units position. [Exact H1](https://github.com/tharunekam/open-math-agents/blob/8199cafd112c09a2f43041ecf0c4f6c00403bd1e/reductions/oeis-a116943.R1.lean#L17) · [Imported sequence definition](https://github.com/tharunekam/open-math-agents/blob/8199cafd112c09a2f43041ecf0c4f6c00403bd1e/statements/oeis-a116943.lean)

The witness file gives all 40 digit strings, with at most 21 digits each. If direct reduction of `Nat.digits` proves costly, `Nat.digits_ofDigits` certifies each little-endian list from its base, digit bounds, nonzero final digit and recomposition. Count 4 on the whole list and 3 on its tail. The observed counts range from 1 to 10. Low. Forty numeral cases. The explicit-digit route avoids relying on well-founded reduction for a numeral as large as 2⁴⁸.

The OEIS entry attributes the all-exponent conjecture to Frank Adams-Watters and gives values through exponent 88. [OEIS A116943](https://oeis.org/A116943)

## 3. `oeis-a303363.R1.H1`

For each integer $2≤n≤41$, the representation $n=T(x)+T(y)+2^c+2^d$ exists with $x≤y$, $c≤d$ and $c$ even. [Exact H1](https://github.com/tharunekam/open-math-agents/blob/8199cafd112c09a2f43041ecf0c4f6c00403bd1e/reductions/oeis-a303363.R1.lean#L17) · [Imported sequence definition](https://github.com/tharunekam/open-math-agents/blob/8199cafd112c09a2f43041ecf0c4f6c00403bd1e/statements/oeis-a303363.lean)

The witness file gives an explicit quadruple for every n. Prove positivity of the filtered product’s cardinality by membership of that tuple. `Finset.mem_product`, `Finset.mem_range` and ground arithmetic cover the square-root and base-2-log range bounds and the defining equality. At n=41 the tuple (0,6,2,4) gives 0+21+4+16. Low to moderate. One tuple-membership lemma and 40 arithmetic instances. The certificate avoids enumerating a four-factor product inside each Lean proof.

Zhi-Wei Sun lists the universal version as a conjecture, gives a table through 10,000, and reports numerical verification through 10⁹. [OEIS A303363](https://oeis.org/A303363)

The evidence files record the immutable tree identities, the two-commit advance from the exhaustively read trees, all open PR filenames, numerical witnesses, and data types. Target and worker ownership are still subject to the coordination state when future work starts.
