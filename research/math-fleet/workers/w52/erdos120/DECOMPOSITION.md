# Erdős 120 — compact witnesses and the cost of translation blockers

Target: `Erdos120.erdos_120` ([statement](https://www.lefttosolve.com/p/Erdos120.erdos_120)). The signed desk assigned the exact root to this worker with zero other workers at issue. The canonical source is Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The required proof path is `proofs/Erdos120.erdos_120.lean`.

The accepted R2 reduction splits normalized decreasing positive sequences tending to zero into two obligations. The first is present on upstream main. The remaining obligation covers sequences whose consecutive ratios tend to zero. R3 gives an alternative finite hitting formulation. For each bounded parameter box it asks for holes of small total length that meet every affine copy, keeping the sum of the costs below one over all boxes. Earlier open filings concern descendants. Keep root ownership and attribution separate from those filings.

## Finite interval obstruction

Fix a positive slope s and a translation interval [L,R]. Cover the source pattern by k intervals [u_i,v_i] and the holes by m intervals [l_j,r_j]. Write W_A and W_U for the sums of interval widths. If every translate with b in [L,R] hits a hole, then

    R − L ≤ k W_U + m s W_A.

Indeed, for a hit from source interval i into hole j the translation lies in [l_j − s v_i, r_j − s u_i]. These km intervals cover [L,R]. Their sum of lengths is the displayed upper bound. Overlapping intervals, repeated intervals, and point intervals are allowed. Positive slope is sufficient as an obstruction because success for a full box requires success on its positive slice.

For a nonnegative decreasing null sequence a_n, cover the first N terms by singletons and the remaining terms by [0,a_N]. Thus R − L ≤ (N+1) W_U + m s a_N. In particular any union of m intervals that hits every translate of a fixed superlacunary pattern over a unit translation window, with W_U ≤ 1/(2(N+1)), must have m s a_N ≥ 1/2. A finite certificate at a fixed hole count can therefore fail even if the number of tested pattern points is increased. This is a necessary condition. Constructing cheap blockers with sufficient complexity remains open.

## Independent proof obligations

1. Inner regularity upgrades any measurable positive witness to a compact positive witness. A compact witness avoids a set exactly when it avoids the closure under all nonzero affine maps.
2. For compact parameter sets and a closed witness, a finite subpattern already certifies avoidance, via a finite subcover. A finite weak-numerical grid alone supplies no such certificate.
3. Relate the number of hole intervals to the diameter of the remaining tail, and develop estimates allowing that number to grow fast enough.
4. Analyze residual sets of slopes under successive dilations. A measure-zero residual does not by itself rule out every slope.

The universal theorem has one unresolved mathematical goal. This checkpoint supplies no root checker verdict or prize claim.
