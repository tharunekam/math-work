# Finite angular-support threshold

Companion to BOUNDARY-PHASE-MEASURES.md. Written numerical consequence, not yet Lean verified.

Suppose all nondefective terminal-path rotation angles lie in a union of j>=1 arcs of total length a<=1/4000 radians. If D>=100000*j and B<=D/8, then an original triangle-free global optimizer must have

    j E > D/800000.

Use the finite angular-capacity inequality (1) with L=16, K=1156, h=1/(100000*j). Since t>=D, t-B<=N(U), and pi<22/7, it gives

    D <= B+4+(22/7)D/16+100000*j*E
         +1156[D(a+(44/7)/100000)+3j].

If j E<=D/800000, each term on the right is bounded by an explicit rational multiple of D: B<=D/8, 4<=D/25000, (22/7)D/16=(11/56)D, the error count <=D/8, and the final term <=1156 D(1/4000+(44/7)/100000+3/100000). The sum of these coefficients is strictly below 1. Contradiction. This permits unlimited lattice types provided their rotations belong to a few sufficiently short arcs; no uniform per-edge approximation assumption. The geometric hypotheses are still conditional, so this does not establish the unrestricted root.
