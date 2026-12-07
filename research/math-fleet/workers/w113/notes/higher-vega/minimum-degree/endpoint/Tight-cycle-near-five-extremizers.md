# Tight six-landmark obstructions arbitrarily close to the sparse-half extremum

For every positive integer \(k\) there is a triangle-free graph \(G_k\) on \(n=30k\) vertices with minimum degree exactly \(n/3\). Six vertices induce a cycle, every vertex sees precisely two of them, and its minimum edge count on a half is
\[
    \min_{|S|=15k}e(G_k[S])=18k^2-7k+2.
\]
Thus the normalized minimum tends to \(1/50\). Nevertheless **the unique maximal triangle-free completion of \(G_k\) is the balanced complete five-cycle blow-up**. These examples locate the distinction between failure of the six-position property in the original graph and failure in a maximal completion. [Six-position endpoint reduction](Direct-D2-endpoint-reduction.md)

## Construction and degrees

Start with five classes of size \(6k\), indexed by the colors of \(C_5\). The six landmarks \(v_0,\ldots,v_5\) have colors \(0,1,2,3,2,1\) in cyclic order. Every vertex receives a label, the two landmark indices to which it will be adjacent, as follows.

| Color | Permissible labels | Number of vertices per label |
|---|---|---:|
| 0 | \(\{1,5\}\) | \(6k\) |
| 1 | \(\{0,2\},\{0,4\},\{2,4\}\) | \(2k\) |
| 2 | \(\{1,3\},\{1,5\},\{3,5\}\) | \(2k\) |
| 3 | \(\{2,4\}\) | \(6k\) |
| 4 | \(\{0,3\}\) | \(6k\) |

Put \(v_i\) in the group labeled \(\{i-1,i+1\}\), modulo six. Two ordinary vertices are joined whenever their colors are adjacent in \(C_5\). A vertex is joined to a landmark precisely when its label contains the landmark's index. The prescribed landmark labels agree on both ends of every landmark pair.

Every edge respects the \(C_5\) coloring, and the six landmarks induce precisely \(C_6\). Summing the groups containing each landmark gives degree \(10k\). Ordinary vertices of colors 0, 3 and 4 have degree \(12k\). The other ordinary vertices have degree \(12k-1\). Thus there are exactly six tight vertices. The complete five-cycle has \(180k^2\) edges. The six landmarks each lose \(2k\) incident edges. Two lost edges join two landmarks, so exactly \(12k-2\) edges are missing overall.

Every pair of vertices whose colors are incompatible in \(C_5\) already has a common neighbor. For two ordinary vertices, use an ordinary vertex in a common neighbor color. For one landmark and one ordinary vertex, the landmark has an ordinary neighbor in each of its two neighboring colors. For two distinct landmarks whose colors are incompatible, their positions are one of the seven distinct pairs appearing as labels in the table, each represented by an ordinary vertex. The finite verifier checks this statement for all pairs of the fifteen occupied cells, including coincident cells. Consequently an extension can add only missing edges of the original complete five-cycle. Those edges are jointly compatible with triangle-freeness, which proves uniqueness of the maximal completion.

Already the missing-edge count and the balanced five-cycle's minimum imply \(e(G_k[S])\ge18k^2-12k+2\) for every half. This simpler bound proves the limit directly. The following argument obtains the exact correction.

## A minimizing half

Take all vertices of colors 1 and 4. From color 2 take the two landmarks, all \(2k-1\) ordinary vertices labeled \(\{1,3\}\), and \(k-1\) ordinary vertices labeled \(\{3,5\}\). This adds \(3k\) vertices. In the complete blow-up its only internal edges are the \(18k^2\) between its vertices of colors 1 and 2. Each selected color-2 landmark loses \(2k\) neighbors of color 1. Each selected ordinary color-2 vertex loses one of its two potential color-1 landmark neighbors. This deletes \(4k+(3k-2)=7k-2\) distinct internal edges.

For the lower bound, separate the six singleton landmarks and the nine ordinary label-and-color groups. Each of the fifteen cells is independent and each pair of distinct cells is either completely joined or empty. The capacities are affine integer functions of \(k\). Along any transfer between two cell occupancies at fixed total, the unordered energy is concave: its only quadratic term has coefficient either zero or minus one. Moving to a better endpoint and repeating therefore attains a minimum at full or empty cells and at most one residual pivot. All these endpoints are integral for integer \(k\).

The verifier enumerates all \(15\cdot2^{14}=245{,}760\) possible full sets with a pivot outside the set. The mass and capacity inequalities for a chosen policy describe an interval of integers \(k\ge1\). There are 63,756 policies with a nonempty domain, yielding 4,875 distinct quadratic-and-domain pairs. After subtracting \(18k^2-7k+2\), it tests the finite interval endpoints and, for each convex quadratic, both integers nearest its stationary point when in the domain. For an unbounded domain it additionally checks the asymptotic sign. Every exact difference is nonnegative. [Python verifier](verify_tight_cycle_c5_family.py) · [Complete arithmetic receipt](tight-cycle-c5-replay.json)
