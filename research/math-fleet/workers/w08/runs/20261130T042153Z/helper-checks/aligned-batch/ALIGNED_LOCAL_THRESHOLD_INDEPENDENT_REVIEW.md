# Independent review: exact aligned local-threshold certificate

**Pass for exact arithmetic, ordinary mathematics, static Lean source and named guard fidelity. Actual pinned compilation remains pending.**

Source SHA256 `3f961037d897e3ee442518a12adc56503b25f992c3a56695e846811250290216` (3400 bytes); named guard SHA256 `14534cab3ce2f620c62e5fd8c80ecf9d8ae860a1a28cb3b913e36bbecf425cab` (634 bytes).

At the exact endpoint in the source, independent computation confirms that the width-19 Mersenne modulus `2743489034562276000` divides `N+1`, the full window has 23-valuation 19, the central binomial coefficient has 23-valuation 19, and `2N<23^38`. The window remainder is exactly `10·23^19` modulo `23^20`. Direct digit addition, Legendre floor differences and a separate residue-filter computation all produce carry indices `{1,20,…,37}`.

The three private proofs are sound at source level. The first evaluates a fixed 19-term product remainder. The second derives the exact window valuation using prime-power divisibility, with the required nonzero product premise. The third applies the documented finite Kummer identity with logarithmic bound 38. Its use of ordinary `decide` is confined to a finite filter and cardinality. No huge binomial coefficient is expanded, no native evaluator is trusted, and no conjecture theorem is imported.

The named guard has exactly the same type as the public theorem after whitespace normalization and uses an explicit `_root_` reference. The unchanged deployed adapter's pure policy and assembly functions pass; it selects one public theorem and one guard for actual axiom reporting. The assembled SHA256 is `7fe35badccf08bc41caf999e5a5aee26d099909a15372ad4e3b6d9c1201bd313`.

The numerical Mersenne side conditions and the entire small-prime payment table were also independently reproduced. Those are contextual arithmetic checks; the selected public Lean theorem states only alignment, the two prime-23 valuations and the strict size inequality. It does not assert full-window divisibility, other large-prime payment, an arbitrary-height family, or a counterexample to the original conjecture.

No blocking source-review findings remain. Actual Lean execution, dependency axioms, immutable remote provenance and full request validation are separate pending gates.
