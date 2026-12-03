# Admission of the exact Erdős 1052 modular-arithmetic step

**Pass at the recorded snapshot.** The target is `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R3.H1`. It states the two divisibility consequences of the residues of a natural base modulo 3 and the parity of its natural exponent. It assumes no primality.

The review used main `8f25765fb90e6a449159638d3082a1cd62b03583` for exact source reads. At the last observation, 2026-11-30 07:22:33 UTC, main was `56874291a02b0ae0984d9e390993087dd65f5ea4`. The complete comparison added only `proofs/oeis-a303429.R1.H1.lean`, so every inspected Erdős 1052 source remains unchanged. The registered parent reduction has Git blob `eafb101422076057818db4259acd1a3785e6e857`.

## Automatic closure was checked

The complete baseline filename tree contains 2,104 Erdős 1052 proof files and 3,719 reductions. Both complete main comparisons contain no change to that family. No exact proof or descendant reduction exists for this H1, and no direct proof exists for any ancestor.

The executable audit also excludes automatic closure. For each reduction whose body has not been read, it provisionally requires only the larger of two hypotheses or the highest child index actually seen in the tree. This is deliberately more permissive than its real requirements. The repository's registration logic and unchanged linter require 2–4 consecutive hypotheses. Each fetched source replaces the lower bound with its actual arity. A descending-depth propagation therefore computes a superset of the registered closure, treating every proof path as already solved.

The exact H1 and all five earlier ancestors, including the full root problem, are absent even from this permissive closure. Sixty-one immutable reduction bodies were sufficient; their Git blobs, SHA256 hashes, arities and `main` hypothesis chains were verified and preserved. The algorithm, complete family filename set, final certificate and source cache are included for reproduction.

The immediate parent has alternatives R1, R2 and R3. All actually require H4. The R3 H2/H3 proof files do not close it, and proving this H1 would still leave H4 open. The parent comment calling H1 “proved” is descriptive prose, not a checked proof artifact.

## Ownership, exclusions and pending work

The exact target hashes to w07. Initial CONTROL revision 368 had w07 generation 5 with no target and no competing ancestor, descendant or exact-target lease. The final independent read of CONTROL revision 375 at commit `2e718f184b020e99f7dae141a2acb70cf1299dca` confirms the controller's subsequent legitimate take: w07 generation 5, target generation 1. Explicit assignments are empty. A different worker's active Erdős 1052 obligation lies on the disjoint R1 branch.

Every changed filename in the seven final open PRs, across all bases, was checked. None overlaps this target or its ancestors or descendants. The unchanged generic helper requests were separately inspected and concern unrelated affine/group-counting declarations. The full open-review registry, status overrides, community review and all settled-elsewhere files contain no Erdős 1052 exclusion entry.

This is a dated admission snapshot. Publication still requires current ownership, current source/PR re-admission, the unchanged official checker, the exact target guard, and the allowed-axiom audit. No remote mutation or external-service claim was performed by this reviewer. `ADMISSION.json` records the exact source identities and observations.
