# Independent review of the row and exclusive-prime strengthening

Session `sess-20261211-2258-08fc`; reviewer `audit_prs`.

**The mathematics, all three source modules and all fourteen exact contracts pass source review. Joint hosted Lean verification and the fresh kernel result remain pending. No registered conjecture or official upstream checker acceptance is claimed.**

## Local row theorem

The arbitrary-multiplier theorem is a valid strengthening of the planned `h=1` case. The charged factor `e` divides positive `h`, hence `e≤h`; a failed screened row would give `86434013≤e*gcd(r,T)≤h*gcd(r,T)`, contradicting the strict hypothesis. The theorem certifies the specified row. The other factor `T` only needs positivity. Its finite-set and all-row corollaries retain that distinction and multiply the actual other rows.

## Actual exclusive prime selection and count

For every failed row, the file chooses the established pair of distinct inert prime obstructions and retains exactly those absent from the other-row product. Each retained prime divides the positive correcting multiplier by the original `charge_prime` theorem, so membership in its actual prime-factor set is proved.

A gcd below9283 prevents either selected prime from being shared, producing two exclusive primes. A gcd below86434013 prevents both being shared, because their coprime product would divide the positive gcd and exceed it. The low and intermediate gcd classes are disjoint, so their row weights are exactly two and one.

The cross-row disjointness argument is sound: a selected prime dividing row `r` divides the other-row product for any distinct row `s`. It therefore cannot also be selected for `s`. Consequently the selected union has cardinality at least `2U+V`; the proof does not count a common prime twice.

## Multiplier product and spacing

The selected union lies inside the finite prime-factor set of `h`. Its product therefore divides the squarefree prime-factor product, which divides `h`. This uses distinct prime factors, rather than treating arbitrary individually dividing factors as if their product must divide.

Sorting the finite set preserves length and product and gives strict order. Distinct natural numbers in residue class3 modulo4 differ by at least four. The explicit recursive `progressionProduct` therefore has the intended factors9283,9287,9291,... . Its induction has the correct empty product and count, and monotonicity uses positive initial terms. The final theorem bounds the actual multiplier by this product through the proved selection; it does not assume the required prime list without constructing it.

## Boundary cases and exactness

- Empty `S` gives `U=V=0` and the valid bound `1≤h`.
- A singleton has other-row product1 and correctly demands two exclusive primes from a failed screened row.
- `gcd=9283` belongs only to the intermediate class. `gcd=86434013` belongs to neither strict class.
- Positivity of the multiplier, screened row, and other-row product is retained where used.
- General arithmetic lemmas include empty lists, zero count, and step zero correctly. Positive start is required only where product positivity or monotonicity needs it.
- All fourteen contracts match the exact source statements; the norm and screen predicates are expanded. The only retained arithmetic function is the reviewed explicit recursive progression product.
- Existing attribution to a62e, a639,91c7b2 and062e is preserved.

The stronger necessary bound still does not construct a successful correcting multiplier. The large-prime control and registered conjecture remain open.

## Verification status

The six arithmetic source theorems and six contracts previously compiled, with twelve permitted type/axiom reports. Their first fresh-kernel invocation failed because its subprocess could not locate `lean`; the parent preserved those diagnostics and is rerunning with the exact runtime binary directory on `PATH`. This review does not label that failed run accepted.

The row and exclusive-prime sources require the actual hosted strict compilation and complete fresh replay. The planned six-source joint gate should bind the exact sources and fourteen contracts to its raw receipt. Source hashes and this review's precise status are recorded in `independent-review.json`.
