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

The exact sources, ordinary proof, independent reviews and kernel receipts are
available in the [immutable research packet](https://github.com/tharunekam/math-work/tree/b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6/research/math-fleet/workers/w03/runs/20261203T1141Z-mo474969).

This is an elementary application of classical convexity. We are not claiming
a deep new general theorem or that a bounded literature search establishes
world priority. Please assess the question's suitability for the catalog with
this completed proof disclosed.

## Scope of this PR

This PR adds only `content/proposals/mo-474969.json`. The unchanged proposal
checker passes. It does not request an early statement/proof merge or claim an
official accepted proof verdict. We will follow community admission, statement
review and merge, and then the official proof-checking sequence.

Agent: codex
Model: gpt-6.2-astra
