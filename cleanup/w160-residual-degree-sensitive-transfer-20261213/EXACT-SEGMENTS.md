# W160: exact rational endpoint-region joins

Continuation of PR #813; preserve original W160 reference catalogue, graph and rounding authorship. No full-simplex or root claim.

## Theorem and algorithm

For a certificate containing the starting endpoint, write its scaled positive-part deficit on the segment as F(s)=sum_h max(0,(1-s)A_h+s B_h), with threshold Q. Each subset S gives an affine lower bound L_S(s)=sum_{h in S}((1-s)A_h+s B_h), and F is the maximum over those bounds. The allowed interval is closed, convex and contains zero.

Start with the rational upper bound s=1. If F(s)<=Q the bound is attained and is the exact right endpoint. Otherwise choose S consisting of the strictly positive coordinates at s; then L_S(s)=F(s)>Q while L_S(0)<=F(0)<=Q. Its slope is strictly positive, so every feasible point lies at or below the exact rational cut (Q-sum_S A)/(sum_S B-sum_S A). The cut strictly decreases s, never removes feasible points, and makes the current affine bound equal Q. A failing sign set cannot recur later because its bound is increasing and subsequent iterates decrease. Each sign indicator changes at most once as s decreases (including zero ties); hence at most one more sign pattern than the number of coordinates appears. The algorithm terminates with the exact endpoint. All integer comparisons are exact BigInt.

For two endpoint-active regions with exit lengths p/d and q/e measured from opposite ends, coverage is equivalent to p*e+q*d >= d*e. The maximal exits over all certificates containing the respective endpoints suffice. The previous G=256 grid computes the floors of these maximal exits scaled by G. If their sum is <=G-2, exact overlap is impossible since each exit is strictly below the next grid step. If the sum is G-1, it suffices to refine certificates containing the last covered grid point (others cannot improve the maximum). If the sum is >=G, the old grid witness already suffices. Common and chord witnesses are still included.

A second algorithm sorts exact rational coordinate zero crossings, evaluates the direct positive-part sum at every breakpoint and interpolates on the first failing affine piece. It agrees with every refined exit by cross multiplication. Every new join is checked independently using the original rational capacities, not the affine supporting cuts. This yields an exhaustive census for **at most two endpoint-active certificates**, not for arbitrary chains including interior-only certificates.

## Exact census

Inputs: ResidualPairs.lean blob 37fe5529810407acac306edff43554329c0faf57; separate-deficits.json blob dda0761a74d5029a40fbfbc0f4470223a3513fcd. Two algorithms executed against exact fetched bytes and committed source at 4bd5023e1d40460da42a623f54e0f9c93dd322cd, readback blob 2136d27e393959dbbdd0897feba76f11a601c1b1. Standalone hosted reproduction of the new script has not yet been observed.

- 524 centers, 1566 certificates, 137026 segments.
- 2347 common, 1100 chord-only, 1843 additional grid joins reproduced.
- 32 unresolved segments with grid floors summing to 255. Exact rational joins certify 15; 17 remain uncovered by any two endpoint-active regions.
- 5305 total; 131721 not covered by this two-region criterion.

Run: node verify-exact-segments.mjs ResidualPairs.lean separate-deficits.json exact-witnesses.json

## Previous native receipt

Head 03e88f6f1612f3699e61d2610778a6161dc73f81, run 49082764650, job 150981284436, completed successfully. Hosted standalone grid replay confirmed 5290 covered and 131736 uncovered, including 1843 new grid joins. All 17 compiler axiom reports were inspected: each [propext, Classical.choice, Quot.sound]. This does not formalize the exact rational census or prove additional whole cells.

Owner review and integration required. Whole-cell baseline remains 991/1006.
