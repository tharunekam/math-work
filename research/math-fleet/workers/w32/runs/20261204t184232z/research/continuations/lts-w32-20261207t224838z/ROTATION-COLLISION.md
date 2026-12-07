# Gaussian collision cosets for relative rotations (research only)

Let w=v+iu be a primitive Gaussian integer with gcd(u,v)=1 and opposite parity. Let A,B be arbitrary finite Gaussian integer masks, and consider actual sets bar(w) A and w B, with disjointness checked separately. Fix a nonzero pin a in A. Write g=gcd(w,a) in the Euclidean ring Z[i], and d=w/g (unit choices do not matter). Every actual equal squared distance from bar(w)a to wb and wc forces

    d | conjugate(b-c).

Proof: expanding the difference of norms yields
    0 = w bar(w)(N(b)-N(c)) - bar(w)^2 a conjugate(b-c) - w^2 bar(a)(b-c).
Thus w divides bar(w)^2 a conjugate(b-c). Any common divisor of w and bar(w) divides 2v and 2iu, hence divides 2 by integral Bezout for u,v. Opposite parity excludes 1+i, so gcd(w,bar(w)) is a unit. Cancel bar(w)^2; then cancel g and apply Euclidean Bezout to coprime d and a/g. This proves the stated necessary condition, not sufficiency.

In particular, each genuine distance fiber lies in a single coset of bar(d) Z[i]. If the Euclidean diameter of B is D, divide the differences by bar(d): both real and imaginary integer coordinate ranges span at most floor(D/|d|). Thus the fiber size is at most (1+floor(D/|d|))^2. Since the distance fiber also lies on a circle (or one point for radius zero), at each fixed real coordinate in the transformed lattice there are at most two points, giving the sharper bound 2(1+floor(D/|d|)). When D<|d| the fiber is a singleton. These are bounds on actual pin collisions; residue labels alone are not a count of all real distances.

Consequently, with n=|B|, K the full palette and any nonzero pin a, K >= n / min{(1+floor(D |g|/|w|))^2, 2(1+floor(D |g|/|w|))}. In particular if one pin is coprime to w and |w|>D, then K>=n. This improves the previous generic large-rotation threshold O(L^2) to O(L) in the coprime-pin regime and applies without any density assumption on B. It does not exclude rotations of bounded denominator or masks whose points all have large gcd with w. No historical novelty claim.

## Reproducible experiments

rotation-experiment.js enumerates actual pinned labels (two algebraic expressions checked for equality), every collision pair via Gaussian division, and full mixed-distance palettes of all pairs of 4-subsets of the 8 nonzero points of a 3x3 square for ten rotations. Actual overlaps are rejected. Finite scope only, not unrestricted optimality. The circle-packing bound is checked for every fiber; exact squared comparisons avoid rounding. For the CRT construction use each split prime of several separated dyadic intervals, assign cyclically to every mixed pair, solve u=t v mod P, reduce its determinant-P integer lattice, and search bounded primitive combinations. All mixed distances are directly computed from coordinates and independently recounted with the quadratic formula. Every assigned prime is verified by direct split-component substitution as well as norm divisibility. The complete gcd is computed, not inferred from an envelope. The weighted masses are diagnostic floating point values only; the relative height bound is exact integer arithmetic. This is the relative-rotation construction proposed by the previous foreground run, now with actual complete palettes. The parameters were chosen experimentally; no universal primitive-short-vector guarantee is claimed.

The algebraic interfaces in RotationCollision.lean are staged, not locally compiled; no independent human review and no official root verdict. The split-component residual identity avoids the impossible integer hypothesis r^2=-1 by giving the exact polynomial identity valid over every commutative ring. The balanced root remains open.
