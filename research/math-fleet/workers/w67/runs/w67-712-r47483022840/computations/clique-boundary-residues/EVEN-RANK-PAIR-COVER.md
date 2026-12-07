# Pair-cover excess forces a density gap for r = 2 (mod 6), r ≥ 8

Let F be an r-uniform family with no complete (r+1)-set. For a uniformly sampled (r+1)-set Q, write i(Q) for its number of edges and a(Q)=r-i(Q). Thus 0≤a≤r. On a fixed host X of size r+t, each missing r-edge lies in exactly t of its (r+1)-sets. There are B=binom(r+t,t-1) such sets and each has 1+a missing r-edges. Consequently B+Σa is divisible by t. If c is the least nonnegative residue of -B mod t and 1≤c≤r, then Σa≥c.

On each host, Σ a(r+c-a) ≥ cr. If any a is at least c, its own contribution already suffices since a(r+c-a)-cr=(a-c)(r-a). Otherwise a(r+c-a)≥ra for every term and Σa≥c. Average over hosts in an arbitrary n-vertex hypergraph, n≥r+t, to obtain

    cr/B ≤ c[r-(r+1)p] + E[i(r-i)],

where p=|F|/binom(n,r). Set m=n-r+1 and q(C)=d(C)/m for a uniformly sampled (r-1)-set C. Two disjoint leaves on the same core correspond to an ordered pair of distinct facets of their (r+1)-vertex union. Hence

    (m E[q²]-p)/(m-1) = E[i(i-1)]/[r(r+1)].
    E[i(r-i)] = (r+1)(r-1)p - r(r+1)(m E[q²]-p)/(m-1).

Combining with E[q²]≥p², then passing to the density limit, yields

    r(r+1)p² ≤ (r+1)(r-1-c)p + cr(1-1/B).

For t=2 this recovers the odd-rank simplex inequality. For t=3 and r≡2 mod 6, B=(r+2)(r+3)/2≡1 mod 3 and c=2. The upper endpoint is the positive root of

    r(r+1)p² - (r+1)(r-3)p - 2r(1-1/B)=0.

At p=(r-1)/r the left-hand side is 2r/B-2/r, strictly positive when r≥8 because B<r². Thus the rank-eight, rank-fourteen and subsequent rank-2 mod 6 simplex densities are strictly below the de Caen endpoint. All conclusions here are upper bounds. The finite physical model, the Lean source for the general residue inequality, and the theorem tying it to the registered density are tracked separately.
