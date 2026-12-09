# Independent audit of OEIS A354457

Reviewed December 2, 2026. The proof has Git blob `80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3` and SHA-256 `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d`. I found no mathematical gap in the argument. This note records the source review and two independently executed finite checks. A Lean kernel verdict requires its own checker output.

## Statement and proof

For every integer $n$ at least 2, the proof shows that each positive $m$ whose square is the product of $2n$ distinct positive integers also occurs as the common product of two disjoint sets of $n$ positive integers. The new sets may use factors absent from the input. The converse follows by taking their union. The square-product candidates are nonempty, since the first $2n$ positive squares have square product. Squaring preserves order on the natural numbers, so equality of the candidate sets gives precisely Schoenfield's equality of minima. [OEIS A354457](https://oeis.org/A354457)

The proof encodes positive integers by their prime exponents. Minimizing total degree with the input cardinality and coordinate budgets fixed yields a downward-closed set. A maximum-height vector can be paired with a sibling of the same height or, in the absence of a sibling, with its parent. Removing the pair preserves downward closure. Each pair difference is a signed difference of unit vectors, with a dummy endpoint for a single unit. A balanced orientation of these edges assigns one vector per pair to each row, keeping every coordinate discrepancy at most one.

The remaining step raises coordinate totals to the target. An element advances one unit when its successor is free. When the chosen row is deficient, the other row is full in that coordinate, and all successors of the deficient row are occupied, the proof swaps a deficient-row element with its successor in the full row and advances a different terminal element of the full row when such a pair exists. The full row's totals are preserved. If this operation is blocked, the union is a single consecutive chain of length $2n$, and the deficient row together with the terminal element is a chain of length $n+1$ ending at the same height. Summing the two arithmetic progressions shows that the deficient row's coordinate total minus the full row's total equals $n(n-2)$, contradicting the deficit. If both rows are deficient, advancing an available terminal element in whichever row contains it respects the budget. The sum of all remaining deficits decreases, and injective prime-power decoding preserves cardinality, disjointness, and both products.

The only mention of the official theorem in the proof text is in the final `type_of%` target. The source contains no added axiom, proof placeholder, unsafe declaration, or native-decision shortcut.

## Reproducible finite checks

Run the saved scripts from this directory with standard Python 3 and assertions enabled.

```sh
python3 -B check_products.py
python3 -B check_inflation.py
```

The product check enumerates strictly increasing positive factorizations using the divisors of the target, allowing 1. For each $m$ from 1 through 4096 and each $n$ from 2 through 5, it compares existence of a $2n$-factor representation of $m^2$ with existence of two disjoint $n$-factor representations of $m$. Both existence tests use the same factorization enumerator and examine their own target. All 16,384 decisions agreed.

| Row size | Admissible products through 4096 | Least admissible product |
| ---: | ---: | ---: |
| 2 | 3513 | 6 |
| 3 | 1200 | 36 |
| 4 | 316 | 240 |
| 5 | 7 | 2520 |

The inflation check exhausts ordered disjoint equal-size rows in `{0,1,2,3} × {0,1,2}` for row sizes 2, 3, and 4 and both choices of coordinate. Successors may lie outside the starting box. It checks the new rows' cardinalities, disjointness, and both coordinate sums whenever the first row has a strictly smaller selected-coordinate total. Of 112,200 oriented coordinate states, 46,064 such strict-deficit states advanced directly and 1,860 required a switch. In three states the first row had no free successor and no valid switch. All three satisfied the exceptional chain identity $n(n-2)$. Both saved scripts exited successfully on replay.

## Public record

OEIS revision 37, dated May 11, 2024, predates the general conjecture. Revision 64, dated June 4, 2024, contains the conjecture attributed to Jon E. Schoenfield on May 12, 2024. The official data file still carries revision 64. [Revision 37](https://github.com/oeis/oeisdata/blob/4b7c7bc19699ff6cdf45e69cb506dfa332ba6751/seq/A354/A354457.seq) · [Revision 64](https://github.com/oeis/oeisdata/blob/0b64b7f5efbb8bb148cf6a78fc336bc38828970a/seq/A354/A354457.seq) · [Current OEIS record](https://oeis.org/A354457/internal)

I found no earlier general proof in the OEIS entry or targeted exact-ID searches of the Google DeepMind formal-conjectures, Epoch LeanOpenProblems-results, and Eppie oeis-proofs repositories. The forum thread linked from OEIS could not be retrieved. These checks leave historical priority unresolved. [OEIS source and links](https://oeis.org/A354457) · [Google DeepMind](https://github.com/google-deepmind/formal-conjectures) · [Epoch](https://github.com/epoch-research/LeanOpenProblems-results) · [Eppie](https://github.com/Eppie/oeis-proofs)
