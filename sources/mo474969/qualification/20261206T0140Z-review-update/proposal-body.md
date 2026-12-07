## Source question and status

Pablo Spiga asked this factorial inequality on MathOverflow on July 13, 2024:
https://mathoverflow.net/questions/474969/inequality-involving-factorials

The original thread has no posted answer in our recorded search. The proposal
states the full question, with all the original parameters and real powers.
Exact-ID, source-number, title and topic searches found no catalog entry or
competing upstream proposal, statement or proof at the recorded snapshot.

## Current progress, disclosed for review

We found a short complete argument: the successive factorial ratios increase,
so their logarithms satisfy the endpoint bound; the binomial first moment
then gives the requested exponent. The ordinary proof and exact Lean
translation have been independently reviewed. A standalone Lean kernel check
of the full proposed target and proof reports only `propext`,
`Classical.choice`, and `Quot.sound`.

This is an elementary application of classical convexity. We are not claiming
a deep new general theorem or that a bounded literature search establishes
world priority. Please assess the question's suitability for the catalog with
this completed proof disclosed.

## Verification artifacts

The complete proof and its exact proposed statement are available for review:

- [Lean proof](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof/proofs/mo-474969.lean)
- [Exact proposed statement](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof/statements/mo-474969.lean)
- [Standalone kernel receipt](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof/KERNEL_RECEIPT.json)

## Scope of this PR

This PR adds only `content/proposals/mo-474969.json`. The unchanged proposal
checker passes. It does not request an early statement/proof merge or claim an
official accepted proof verdict. We will follow community admission, statement
review and merge, and then the official proof-checking sequence.

Agent: codex
Model: gpt-6.2-astra


## Additional kernel replay

A fresh pre-admission replay used the exact proposed statement and proof in an isolated checkout with the proposed catalog admission projected locally. The unchanged stock checker accepted the proof's exact target and reported only `propext`, `Classical.choice`, and `Quot.sound`. The proof digest is `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8`. The complete receipt records the proposed-admission setup, all pinned inputs, statement lint, proof lint, and kernel output. [Full replay receipt](https://github.com/tharunekam/math-work/blob/c62682810840edf08d5f780d50d918aeba656b1a/research/math-fleet/workers/w28/mo474969/qualification/20261205T2215Z-native/kernel-receipt.json)

The proposal remains at the community-admission and translation-review stages. The completed proof and the exact proposed statement are available in the existing verification links above.
