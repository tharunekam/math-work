This submission proves the registered six-line full-support leaf of Erdős 19, with its exact existing theorem signature.

The pair-count identity bounds the savings from large lines by 23 and their total incidence by 21. The absence of a five-coloring forces the six large lines to intersect pairwise. A nonconcurrent configuration would have at least 22 incidences on the thirteen points, so the six lines share a center.

The six pairs of tips fill the remaining twelve points. A coordinate equivalence transports the configuration to six canonical triples. A kernel-checked table covers all 78 point pairs with six triples and sixty two-point lines. The colors are the sums of the two tip indices modulo 13.

The proof preserves the original W9061633 incidence argument and uses the W9061618 boolean table soundness lemma. The repaired source supplies explicit finite-set types in the two pairwise-disjoint declarations and uses the compact table checker for the finite coloring certificate.

## Exact source and prerequisite

The proof target is `proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H1.lean`.

The immediate prerequisite is `reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.lean`, with Git blob `4ba24d7b62ebe1187827af578fdc9c3e1ab7c7c4`. Its original signed submission has receipt 69517 and submission identity `1957e19691fb116c83d7a887`.

The checked source branch is `batch/w9061633-erdos19-six-source-repair-d8942c09` at `9b361c68cd0fe7c5f2ef1087c6a290a57b9c4bff`, based on canonical commit `d8942c097a7b992149be2db8e58cd76f35b9d653`.

## Native verification

The exact unchanged stock checker is queued in run 48244923753. Its completed raw verdict and full checker receipt will replace this paragraph before publication.

The native environment uses Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

## Publication sequence

Track the existing signed prerequisite through receipt 69517. After its exact source is canonical and the child has a clean native verdict, create a fresh one-file branch from current canonical main and run the stock checker on that clean branch. Bind the final before-and-after signed and earliest-PR maps to the submission receipt.
