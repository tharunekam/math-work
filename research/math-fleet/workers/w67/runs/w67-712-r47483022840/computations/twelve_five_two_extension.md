# Five-clique order-twelve two-link obstruction

W67, w67-712-r47483022840, generation 1. Disjoint scheduled K5^3 work; not a root solution.

Assume the previously established native lower bounds T(10) >= 20 and T(11) >= 29 for the minimum number of triples meeting every five-set. If a 39-triple cover on twelve vertices exists, every degree is at most ten and total degree is 117. The degree deficits from ten sum to three. Hence its degree pattern is exactly one of (eleven 10s, one 7), (ten 10s, one 9, one 8), or (nine 10s, three 9s). Call the degree-ten points high. Every pair of high points has positive codegree: deleting them leaves 39-20+codegree >= 20 triples.

## New structural reduction to a light high pair

In the first two degree patterns at least one high pair must have codegree exactly one.

* Eleven high points: the seven triples containing the low point contribute one high pair each; the other 32 triples contribute three each. The total high-pair incidence is 103 < 2*choose(11,2)=110.
* Ten high points: let a,b,c be the numbers of triples containing zero, one, or two low points. Then a+b+c=39 and b+2c=17, so a=22+c, b=17-2c. Total high-pair incidence is 3a+b=83+c. If each high pair had codegree at least two, c>=7, while c<=8 (the smaller low degree is eight). When c=7, that smaller low point has exactly one link pair on the ten high points. Delete an endpoint of this pair; all four-subsets of the remaining nine high points, together with the smaller low point, must contain a high-only triple. The induced nine-point family is therefore a cover of four-sets by triples. The already kernel-checked tetrahedron extremal value ex(9,3,4)=54 requires at least 84-54=30 triples, but a=29. When c=8, the smaller low point has no link pair at all. The ten high points would cover all four-sets, requiring at least 120-75=45 triples by the checked ex(10,3,4)=75, but a=30. Contradiction.

For the remaining nine-high pattern, write c for the number of triples with two low points and z in {0,1} for the number with all three low points. The high-only count is 12+c+2z, the one-low count is 27-2c-3z, and total high-pair incidence is 63+c+3z. If no light high pair exists then c+3z>=9. This is a necessary condition, not an exclusion of that pattern.

Deleting a codegree-one high pair leaves exactly 20 triples on ten points. Adding one point back produces a 29-triple parent of maximum degree at most nine (from the eleven-point deletion bound T(10)>=20), with nine link pairs. The second point has ten link pairs, exactly one incident to the first point. This gives a useful classification target at order ten. It does not assert that every optimal ten-point parent is the earlier explicit witness.

## Exact obstruction above the previously committed explicit ten-point witness

For that specific witness, all nine-pair extensions with degree at most nine were exhaustively enumerated: only four labelled links survive. None has a ten-pair extension with exactly one pair incident to the first new point. The independent second replay ignores all degree ceilings on the ordinary pairs and still excludes all forty choices of the spoke (four first links, ten possible endpoints).

Completeness of the first search: every unhit cap requires one of its available pairs. Branch over every such pair, reducing the budget and the two residual degree capacities. Once all caps are hit, branch over every remaining allowed pair to enumerate exact-budget padding. Maximum-hit, available-pair-count, total-capacity and required-degree tests are necessary conditions only. The selected set determines the remaining rows, budget and capacities, so revisiting it cannot add solutions. The second independent search chooses the unique spoke first, deletes caps it hits, and branches only over ordinary pairs; no degree capacities are used in that replay.

Source: computations/twelve_five_two_extension.py, commit 764c7037feb5cafa2aec6c663aed9cf9e3872532, Git blob 78666bf0c1883973a374251118e4889d4edf5867, SHA-256 3ee82074ad3602b47233052cbef51d52c00375bdb29c6bac291184f9416f593c. The executed 3951-byte source was hashed locally and the committed blob was read back with matching Git hash. Command python /tmp/w67_two_extension.py, exit 0. Actual stdout:

```
ten-parent first extensions 4 states 5910
second extension histogram [(0, 4)] states 3479
first link ['02', '17', '25', '36', '38', '48', '49', '68', '89']
one-spoke unrestricted successes 0 cache CacheInfo(hits=165, misses=3361, maxsize=None, currsize=3361)
first link ['08', '12', '16', '24', '26', '27', '39', '47', '58']
one-spoke unrestricted successes 0 cache CacheInfo(hits=200, misses=3419, maxsize=None, currsize=3419)
first link ['04', '12', '16', '26', '36', '38', '45', '68', '79']
one-spoke unrestricted successes 0 cache CacheInfo(hits=208, misses=3243, maxsize=None, currsize=3243)
first link ['06', '13', '24', '27', '47', '48', '49', '56', '89']
one-spoke unrestricted successes 0 cache CacheInfo(hits=186, misses=3196, maxsize=None, currsize=3196)
```

Lean terminal candidate FleetHelpers/FiveCoverTwoExtension.lean, commit 04bee69c91c2c6b1d874c87394a2c5f8fd9ca5d6, states all forty terminal rejections and the generic one-spoke transport using the pruned search completeness theorem. The latter dependency is already queued in 47567540661; reuse its verified OLean when available. The first-stage roster remains native, and the complete classification of optimal ten-point covers and remaining degree-nine pattern are open.

Separately, the original pinned run 47550624332 has completed successfully; its downloaded archive, internal OLean hashes and eight axiom exports have been independently checked. Receipt: verification/five-cover-pivot-and-thirteen-kernel.json, commit 5632c72eafd8f821ab43928e9e123d5dcf9ffda9. The verified affine and thirteen-triple representative terminal bounds are now usable as dependencies. No unapproved axioms in audited exports. This is not a registered upper bound for every ten/eleven-point family.

The order-twelve finite gap remains 180 versus 181 (conditional upper bound); the explicit density and Erdős 712 root remain unresolved.
