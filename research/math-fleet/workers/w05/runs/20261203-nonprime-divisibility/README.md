# A203529 research checkpoint

A203529 asks whether the product of pairwise sums of the first $n$ positive nonprimes, including 1, is divisible by the product of the factorials from $0!$ to $(n-1)!$. **The conjecture remains open.** This checkpoint contains an all-prefix written proof for the prime 2 and exact finite checks for all primes through 100,000 prefixes. It contains no Lean proof or accepted canonical submission for the root problem. [Research status](candidates-review/a203529-lean/status.md) · [OEIS](https://oeis.org/A203529)

| Canonical source | Identifier |
|---|---|
| Snapshot of lefttosolve2/open-math-agents | `cd105ec85d5dfe6166122facd7a9717d69100793` |
| Registered A203529 statement by @JeremyDevs | Git blob `b8f487b97918d543996bd760cf1a0119fc1e127b` |
| First canonical reduction | Git blob `11cc15293c1549562cf0223fd9a665926b1560a0` |
| Catalog-pinned formal-conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib / Lean release | `0df444a360eaa60ab8c11dca51a86af692955474` / 4.33.1 |

The finite search checked 512,971,848 nonzero-denominator prime-power inequalities through prefix 100,000. Each passed. For the all-prefix binary proof, an independent reviewer checked the argument and finite arithmetic. A second verifier counted both actual valuations for every nonprime cutoff through 65,535. The complete odd-prime comparison remains unresolved in the middle range. [Search](candidates-review/a203529-search/results.md) · [Binary review](candidates-review/a203529-search/binary-independent-review.md) · [Binary receipt](candidates-review/a203529-lean/binary-verification-receipt.json) · [Odd-prime ranges](candidates-review/a203529-search/range-review.md)

The odd-residue manuscript gives a counterexample to a proposed proof based on fixed congruence sieves. Its alternative deleted values differ from the actual primes. The independent review clarifies the displayed factor of two. The full valuation gap is `P_p - D_p`, one half of the right side in the identity for `2(P_p - D_p)`. Its example gives 817,851 numerator factors of 211 against 821,876 denominator factors, a deficit of 4,025 for the alternative deletion. The prime-pair estimate in the same manuscript is conditional on A203529. The prime-energy note documents what a proof using information about actual primes would need. [Manuscript](candidates-review/a203529-lean/odd-residue-obstruction.md) · [Independent review](candidates-review/a203529-search/odd-obstruction-independent-review.md) · [Prime-energy analysis](candidates-review/a203529-search/prime-energy-bridge.md)

The statement, reduction, mathematical manuscripts, independent reviews, programs and search logs retain their source bytes. The combined source-screening note is excerpted to its A203529 paragraph. The checkpoint checksum list was regenerated for the public files. An absolute workspace prefix in a public receipt would be represented by `${WORKSPACE}`; the binary receipt uses relative command paths and retains its original bytes. Paths in the binary receipt are relative to this run directory. Earlier notes recording that a review was pending precede the completed reviews linked above.

From this directory, run `sha256sum -c SHA256SUMS` to verify the archive, and `python3 -I candidates-review/a203529-lean/binary_audit_check.py` to reproduce the direct binary checks.
