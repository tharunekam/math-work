# Eight diametral endpoints in a nine-point seven-distance set

Suppose a putative one-rare nineteen-point set contains a fourteen-point eight-distance set, and this contains nine points with at most seven distances. Assume every seven of the nine use seven distances. In particular, every distance graph on the nine points has vertex-cover number at least three. The fourteen points have at most six on a circle, which supplies the no-eight-circle premise for the endpoint rank search.

A diameter graph of cover four with eight endpoints has one remaining site, whose eight spokes all have ranks one through six. The ten graphs and 204 endpoint words in `eleven-seven-core.md` depend only on the eight endpoints and their cyclic, diameter and palette constraints. For 93 words, deleting one endpoint already gives a seven-site set with at most six distances. The earlier endpoint-only Gram obstructions rule out 105 further words: 89 by full cubic rank and 16 by a required nonzero moment vanishing.

Of the six remaining words, five have exhaustive cubic single-observer tables. The sixth is the moving pair of four-vertex regular-pentagon pieces. Its only two possible observers are the two missing pentagon vertices by `two-four-pentagon-observers.md` and `ten-seven-octagon-transfer.md`. Exact substitution gives their complete spoke ranks 54211245 and 13466431. Each creates a seven-site six-distance subset after deleting two sites.

In the five cubic tables, deleting each pair of the nine sites also rules out every choice except one common unmarked distance word. Its saturated cubic algebra begins with dimensions (4,4) and twenty further colon relations. After imposing these, both evaluation spaces vanish. Hence the word cannot be realized even in isolation.

The proof and all 204 dispositions replay with `nine-seven-cover-four-eight.cjs`; the per-word deletions and final Gram receipt are in `nine-seven-cover-four-eight.json`. The conclusion concerns the nine-site case with no seven-site six-distance subset.
