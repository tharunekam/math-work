# Independent mass on every face spanned by two pentagons and the uniform weighting

Use the original 13-vertex Vega graph. For every induced five-cycle C let v_C be the measure assigning 1/5 to each vertex of C. Write U for the uniform probability measure on the 13 original vertices and alpha(w) for the greatest w-mass of an independent set.

## On the 66 individual rays

For every induced C and 0 ≤ t ≤ 1,

    alpha(t U + (1-t) v_C) = 5t/13 + 2(1-t)/5 = 2/5 - t/65.

An independent set I has at most five vertices and meets an induced pentagon in at most two vertices. Each C has a simultaneously saturating I. For 0 < t < 1, equality requires both bounds to be equalities since both coefficients are positive. There are four maximum-cardinality independent masks, 3139, 3340, 4268 and 4739. Of the 66 cycles, 4 have exactly 2 interior maximizers, 36 have 3, and 26 have 4. This gives 220 incidences. At t=1 all four five-sets maximize. At t=0 the maximizing sets are all independent I meeting C in two vertices. Their counts depend on C and are recorded in the exact table.

## On all 2,145 two-pentagon faces

Take distinct induced pentagons C and D and nonnegative u,a,b with u+a+b=1. Put w=u U + a v_C + b v_D and L=5u/13+2a/5+2b/5. There are 2,141 unordered pairs admitting a common five-set meeting both cycles twice. For all those pairs, alpha(w)=L throughout the closed face. The triangular certificate names an actual common maximizing set for every pair.

The four remaining pairs are the Cartesian product C in {118,1264}, D in {790,1936}, in the original flat mask numbering. For these four pairs the exact answer on the whole closed face is

    alpha(w) = L - min(u/13, a/5, b/5).

Indeed, let (k,c,d)=(|I|,|I intersect C|,|I intersect D|). Every independent I has k≤5, c≤2, d≤2. The exceptional pairs have no triple (5,2,2). Hence every such I misses at least one whole unit in at least one coordinate; the least possible mass loss is at least min(u/13,a/5,b/5). Independent masks 312, 3340, 3139, respectively, give (4,2,2), (5,1,2), (5,2,1) for each exceptional pair in the order specified. Their mass losses are precisely the three candidate values, proving attainment including all boundary ties. The four exceptional interiors therefore have strictly smaller independence mass than L. Scaling the same calculation also covers nonnormalized nonnegative coefficients.

## Exact computation

The replay reads the original row table from C00PrimitiveGuard.lean and checks its SHA-256 before enumeration. It verifies undirectedness, enumerates all 8,192 masks, obtains 177 independent subsets and 66 induced pentagons, and checks every one of the 379,665 pair-by-independent-set coordinate comparisons. It independently verifies the three named witnesses on each exceptional pair. The table records the first common witness for each of the other 2,141 pairs and the complete single-ray maximizer sets. A five-vertex induced simple graph with every degree two is a five-cycle.

Run `node pair_independence.mjs` in this directory and compare stdout byte-for-byte to `pair-independence.json`. This is an exact finite graph computation and mathematical proof. A separate source-bound Lean check is required for a kernel receipt of the new face theorem.
