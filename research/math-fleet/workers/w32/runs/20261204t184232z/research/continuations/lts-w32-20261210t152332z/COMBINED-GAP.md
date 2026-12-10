# Combined prime-power gap modulus: stronger uniform bound

The one-prime split-component argument in MULTILEVEL-BUFFER.md works to the entire power of the gap, not just the residue field. This improvement also permits smaller buffer primes when the base consists entirely of units at the buffers.

Write d_j=|h_j-k_j|. For a changed coordinate, cancel the common Gaussian factors in the two cross vectors. If h_j>k_j, the reduced vector has terms delta_j^d_j*u*a and conj(delta_j)^d_j*v*b, with u,v units at both prime ideals over p_j. Its norm modulo delta_j^d_j reduces to
    conj(delta_j)^(2*d_j) * v * conj(u) * b * conj(a),
because all other terms contain delta_j^d_j. The coefficient of b is a unit. Equality of actual integer labels therefore forces b=b' modulo delta_j^d_j. The opposite inequality conjugates the ideal. All these powers are pairwise coprime across distinct buffer primes. Consequently equal pinned labels imply a single combined congruence modulo a Gaussian integer D of norm W=prod_j p_j^d_j.

This is an actual collision constraint, not a count of possible divisor fingerprints. If W>4R², the coset separation sqrt(W) exceeds the disk diameter, giving injectivity. If W>R², the lattice-square proof gives fiber at most two: three distinct equal-label points in the disk and one coset would force twice the circumcenter to be a Gaussian integer. The actual center -a*g_h/g_k has a denominator at a changed prime, because the base pin is a unit there. This is impossible for odd p_j.

Under the original hypothesis R²<p_j for every j, W>4R² whenever sum_j d_j>=2: each split prime is >=5, and one factor already exceeds R². Thus only r nonzero gap vectors (one unit step at one coordinate) can have noninjective cross-copy rows. Every other nonzero gap vector has an injective row, uniformly over the actual buffer angles and exponents. Full-copy palettes satisfy the stronger lower bound
    K >= K0 + (M-1-r)*n0 + r*ceil(n0/2).
This is asymptotically near-linear when the number M of copies grows (r/M tends to zero). It closes even deliberate nongeneric large-prime full-copy amplification at any exponent heights. The bound uses disjoint actual valuations, not an upper envelope.

The extension to W>R² or W>4R² only assumes that every base point is a unit at each buffer prime; no N(a)<p_j hypothesis is needed for those individual row statements. A small-prime construction with large base radius and mostly small combined gap norms is not ruled out by this theorem. It also leaves arbitrary multilevel masks with many sign patterns per gap open.

combined-replay.js recomputes all cross-copy mixed pairs, checks every observed collision difference against the entire combined ideal by exact Gaussian integer division, tests every eligible large-gap row for injectivity, and tests the strengthened complete palette inequality. Same-worker arithmetic replay, not external review. The concrete witness in combined-replay.json is a true actual nongeneric equality with shared endpoint, not merely a congruence. The original finite examples use small diagnostic primes, and no growing weighted target mass is claimed for these examples.
