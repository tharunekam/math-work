# Planar distances in rational spans of independent real radicals

Let d_i be positive rationals with linearly independent classes in Q×/Q×², let u_i∈Q(i) be nonzero, and set V=t+Σ_i Q u_i√d_i⊂C for any t. Each vector has finite support; for finite masks one need only keep finitely many indices. Let A,B⊂V be finite n-point colors, n≥2, and let k count their distinct Euclidean cross distances. Counting their squared distances gives the same k.

If every pair of generator directions is nonorthogonal, then n≤8k+2. For completely arbitrary directions, the same assertion holds unless both colors lie in the same affine coordinate subspace using only one parallel/perpendicular pair of physical directions. If the generator list has no triple of distinct indices with two parallel and the third perpendicular, the only nonlinear exceptional subspace has just one generator on each of two perpendicular directions.

## Recovering a displacement from its squared norm

Independence of the squareclasses gives linear independence over Q of the distinct square-root monomials in the multiquadratic field (equivalently, these are distinct characters of the independent sign changes). In particular the coefficient coordinates of z=Σ q_i u_i√d_i are unique: apply real and imaginary parts. Its squared modulus is

    |z|²=Σ_i d_i |u_i|² q_i² + 2 Σ_{i<j} Re(u_i conjugate(u_j)) q_i q_j √(d_i d_j).

The constant and all the pair monomials are distinct Q-basis directions. The squared norm therefore tells us which nonorthogonal pairs are active and the rational products q_i q_j for those pairs.

Partition indices by their physical directions modulo a quarter turn, grouping parallel or perpendicular directions together. If the support meets two or more such blocks, every nonzero coordinate has a visible edge to each active vertex of another block. Consequently all support indices are recoverable and the graph of visible edges is connected. The norm is irrational. Every other realization of the same label has the same support: the visible cross-block pair excludes a new isolated active vertex.

On a connected graph, if q_i and q'_i give the same nonzero edge products, their coordinate ratios satisfy r_i r_j=1 on each edge. On a graph with an odd cycle all ratios are the same ±1. On a connected bipartite graph the ratios are t on one side and 1/t on the other. Both sides contribute positive diagonal energies E₁,E₂. Equality of the rational constant gives E₁ t²+E₂/t²=E₁+E₂, with at most two positive values of t², hence at most four realizations. At any fixed pin there are therefore at most 4k opposite points with displacement supported in multiple direction blocks.

Without any orthogonal pair, the same recovery applies to EVERY support of size at least two because the visible graph is complete. A support with at least three indices gives only the two simultaneous signs. The factor four is attainable for a two-index support: d₁=2, d₂=5, u₁=1+i, u₂=1+2i and coefficient pairs (1,1),(5/2,2/5) and their simultaneous negatives all yield 29+6√10. This calculation proves sharpness of the per-label factor only.

## Localization

Measure Hamming distance by the number of direction blocks in which two coefficient vectors differ. Two strings at block distance bigger than two have no common neighbors at distance at most one. Two strings at block distance two have precisely two possible intermediates of distance at most one from each, obtained by taking one differing block from each endpoint.

If n>8k+2, any two A points have more than two common B neighbors within block distance one, by the preceding 4k estimate for each pin. Thus the block diameter of A is at most one. Since n≥2, this places all of A in one affine block: fix any two distinct A points and use the fact that every other A point is within one block change of each. A B point outside this affine block has at most one one-block A neighbor and at most 4k multiple-block neighbors. This is impossible under the same inequality. Hence both colors lie in one affine direction block.

A parallel-only block is a physical line, and every circle centered at a fixed point meets a line in at most two points (including radius zero). It gives n≤2k. This completes the claimed nonorthogonal theorem. The forbidden triple condition ensures that if both perpendicular directions occur in a block, each has exactly one generator. In the localized two-dimensional case it is natural to retain that affine two-coordinate rectangular space as a genuine exception: every displacement in it has rational squared norm and the argument does not recover its two coefficient magnitudes separately.

Inside ANY localized parallel/perpendicular block, select orthogonal physical axes along those directions. If a difference uses at least three indices on one axis, its visible pair products include a triangle there, determining all its active coefficients on that axis up to simultaneous sign. The triangle labels the particular axis uniquely even when both axes have triangles. No additional coefficient on that same axis can be hidden, since it would have an edge to every triangle vertex. Hence the physical component along that axis is determined up to sign; the other physical component has at most two possible values from the known Euclidean squared norm. Consequently for any pin all but at most 4k opposite points use at most two radical coordinates on each axis. Arbitrarily sparse masks in this last regime remain outside this deduction.

## The sign of the radicands matters

Independence for signed radicands in Q×/Q×² does not by itself ensure independence after absorbing i into u_i. For example 2 and −2 are independent squareclasses over Q, while the physical generators √2 and (1−i)√(−2)=(1+i)√2 are nonorthogonal and have span √2 Q(i). Two disjoint square-grid masks of n=T² points on horizontally adjacent T-by-T integer grids in this space have O(n/√log n) cross lengths: every squared length is twice a sum of two integer squares of size O(T²), so the Landau–Ramanujan upper bound applies. This contradicts a uniform linear conclusion from signed-class independence alone. Taking positive d_i, or checking independence after replacing them by |d_i| and absorbing the imaginary units, suffices.

## Explicit failure of per-pin recovery at a forbidden triple

Use the three positive independent classes 2,3,5 and the physical generators √2,√3,i√5. Vectors t√2+t^(−1)√3+i s√5 all have squared norm 10+2√6 when the rationals t≠0 and s satisfy 2t²+3/t²+5s²=10. There are infinitely many such vectors. To check this constructively, set Y=5ts. The equation becomes Y²=−10t⁴+50t²−15. On the nonsingular curve

    E: y²=x³+50x²+150x,

put x=−10t² and y=−10t Y. The solution t=s=1 gives R=(−10,−50). The standard tangent formula gives x(2R)=1/4. For any point with x-coordinate of negative 2-adic valuation, the duplication identity

    x(2P)=(x(P)²−150)²/[4x(P)(x(P)²+50x(P)+150)]

decreases that valuation by two. Hence the repeated doublings give infinitely many distinct points and R is of infinite order.

For any two positive multiples of R, with tangency allowed, substituting their nonvertical chord y=mx+c into the cubic gives three roots x(P),x(Q),x(P+Q). The product of these three x-coordinates is c². All are nonzero, since the only finite curve point with x=0 has order two. Induction shows that the x-coordinate of every odd multiple of R has squareclass −10. Write it as −10t² with t∈Q× and put Y=y/(−10t), s=Y/(5t). Substitution returns the quartic and the required original equation. The infinitely many odd multiples have distinct x-coordinates up to the usual sign of a curve point, yielding infinitely many distinct vectors. This is a genuine degeneracy for one pin, not a balanced counterexample.

These are ordinary mathematical proofs. The independent-radical localization and the elliptic calculation do not prove the unrestricted planar Erdős 661 asymptotic.
