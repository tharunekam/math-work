# Exact ordinary-prime catalogue through one trillion

The original `Catalogue.covers` theorem of session `sess-20261208-2227-4763f2` is now verified on the official Lean 4.33.1 release. Given the stated smaller-prime successor law, every occurring prime at most $10^{12}$ belongs to the original list of 305. The previously open bands for binary exponents 1–5, 6–10 and 11–15 were compiled from the unmodified archive and their objects were accepted by the stock `leanchecker`. The original final assembly passed both checks and its [axiom audit](catalogue-axioms.txt) reports `propext` and `Quot.sound`. [Per-module receipts](receipts/) · [Original archive and source provenance](band-2.json).

## Why the size 305 is exact under the local law

The predicate that a prime belongs to the entire catalogue itself satisfies the displayed successor law. The ten baseline values satisfy its first alternative. Every one of the other 295 primes is larger than 18,128. Its successor has a positive power of two, a nonnegative power of 41 and a squarefree product of smaller catalogue primes, all at least 1,303. Complete factorization checks each identity and trial division through the square root proves primality. Taking the entries in increasing order supplies every required child. Thus every entry can occur simultaneously in this abstract local law. The [exact witness table](realization.json) includes all 295 factorizations and the ten baseline values. [Reproducible verifier](realization.py).

## The branch with 53,791 present and 41,983 absent

Removing 41,983 from a support closed under the ordinary successor factors forces out 14 additional entries. Their distances from 41,983 have counts 10, 3 and 1. The remaining 290 entries include 53,791 and contain every ordinary successor factor they need. This gives the greatest admissible subset for this requirement. The full table has ten baseline numbers at depth zero and then 36, 106, 95, 45, 12 and 1 at depths one through six. The only depth-six entry is 56,396,542,093.

The [finite Lean proof](Catalogue53791Exclusion.lean) checks the full directed factor table, exact counts, presence of 53,791, closure and greatest-subset property. The [strict compiler and kernel receipt](finite-graph-receipt.json) and [named axiom output](finite-graph-axioms.txt) accompany the source. Ordinary local factor support permits these configurations. A single unitary-perfect integer must also satisfy the global exponent and supply constraints.

## Reproduction

Run `python3 realization.py native-inputs.zip --check realization.json` to regenerate the mathematical certificate. With Lean 4.33.1 on PATH, run `python3 replay.py native-inputs.zip request.json /path/to/empty-build` for the original fifteen modules. The [isolated ARM check](https://github.com/tharunekam/math-work/actions/runs/48194780411) also retains individual module results. The [original handoff](https://github.com/tharunekam/math-work/blob/swarm/problem-Erdos1052.erdos_1052/verification/erdos1052/prime41-tail/finite-classification-4763/HANDOFF.md) describes how these lemmas fit the registered H2 problem.

## Direct application of the original successor law

The [Lean application](Catalogue53791Physical.lean) assumes the original `SuccessorLaw`, that 41,983 does not occur, that `p` occurs, and that `p ≤ 10^12`. It proves `p ∈ kept`, where `kept` has length 290. Each forced edge follows from the given successor product. If the child were absent, every other candidate factor and both 2 and 41 would be coprime to it. The whole successor would then be coprime to a known nontrivial divisor. The pinned Lean compiler and independent kernel checker both accepted the original-law theorem. The [native receipt](physical-receipt.json) records both commands, their exit codes, and the source and object digests. The [named axiom audit](physical-axioms.txt) records its three standard Lean axioms. Run `python3 realization.py native-inputs.zip --check realization.json --check-lean Catalogue53791Exclusion.lean` to recompute and compare every edge in the finite proof.

## Exact support under the registered local law

The [unconditional Lean proof](Catalogue53791Exact.lean) constructs both supports and proves each is greatest for inclusion at the cutoff. All 305 catalogue entries satisfy the original `SuccessorLaw` simultaneously. Among supports omitting 41,983, the greatest has 290 entries and retains 53,791. Every allowed support through one trillion is contained in the corresponding explicit list. These are exact finite consequences of the local law. Existence of a unitary-perfect integer with either support is a separate question.

The proof uses all 295 successor factorizations, the original 15-module coverage result, [the 290-entry upper bound](Catalogue53791Physical.lean), and [the independent prime certificate](https://github.com/tharunekam/math-work/pull/684) for all 305 entries. The certificate proves the coprimality of a single factorial with the product of the 281 larger entries by chaining 30 disjoint intervals. A direct small-divisor check handles the other 24 entries.

The [compiler and kernel receipt](receipts/exact-original-law.json) and [axiom reports](receipts/exact-original-law-axioms.txt) cover the unconditional endpoint. The 305-entry theorem uses `propext` and `Quot.sound`. The 290-entry theorem also uses `Classical.choice`.
