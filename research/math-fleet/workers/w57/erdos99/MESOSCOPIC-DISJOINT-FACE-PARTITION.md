# Mesoscopic disjoint Delaunay face partition and original nonunit matching

2026-12-10 UTC; w57 generation 3, run w57-erdos99-20261205. Written mathematical corollary of ORIGINAL-DELAUNAY-STRAIN-BUDGET.md and ORIGINAL-LOCAL-PHASE-CHARTS.md at 37707ada336fcbad4f4f0170ad7a83fadf02f189. No independent review or Lean replay of the geometric inputs or this corollary.

## Statement

Let A be an original n-site one-separated global diameter optimizer of diameter D>=160, with the original Delaunay triangulation and notation E, V of the cited notes. Fix r>=16 and tau=1/100. Define

    H = 24 r D + 36 r^2 + 36 r^2 |V| + 180000 r^2 E,
    X = H + 16 n/r.

There is a family of pairwise vertex-disjoint GOOD SHORT ORIGINAL Delaunay faces covering at least n-X original sites. Their total squared-side excess is at most 50E. For every delta>0 there is consequently a subfamily of t disjoint original triangles with all squared side lengths in [1,1+delta) satisfying

    3t >= n-X-150E/delta.                                      (1)

For a triangle-free original optimizer these same triangles yield t disjoint ORIGINAL nonunit edges with squared length in (1,1+delta), each simultaneously excluding every positive integer rational squared-distance denominator q<=1/delta.

## 1. Choose disjoint chart domains without assuming common phase

Apply the local chart theorem with r and tau fixed above. At most H sites fail to have a chart. Tile the plane by half-open squares of side s=r/2. Average the translation of this square grid over [0,s)^2. For any fixed original site the probability of distance <=2 from a vertical grid line is 4/s; the horizontal probability is likewise 4/s. By the union bound the expected number of original sites within distance 2 of any grid line is at most 8n/s=16n/r. Choose a translation with at most that many. Sites exactly on a grid line are counted in the excluded strip.

For each square containing at least one good chart center p, choose one such p and its chart F on U=B(p,2r), with lattice phase Lambda_p. Squares containing no good chart center contain only sites among the H exceptions. No compatibility between phases of different squares is needed.

Every original site x in the chosen square is within r/sqrt(2) of p. The chart is injective and satisfies

    (1-24tau)|a-b| <= |F(a)-F(b)| <= (1+24tau)|a-b|.

Every such x has lattice label F(x), and
    |F(x)-p| <= 1.24 r/sqrt(2) < r-1
for r>=16 (for instance 1.24/sqrt(2)<0.9 and 0.9r<=r-1 for r>=10).

## 2. Lift a lattice triangle partition into each square

Partition the unit triangular lattice into disjoint elementary triangles, as in GLOBAL-NEAR-PHASE-QUADRATIC-MATCHING.md: color axial coordinates (i,j) by i+2j mod 3; for every color-zero lattice point z take {z,z+e_0,z+e_1}. Each lattice point belongs to exactly one such triple; all three edges have length one.

Take any original x in the chosen square farther than 2 from its boundary. Its label and the two other labels of its partition triangle lie in B(p,r). By the local chart theorem these labels have unique original preimages in B(p,3r/2). By the lower Lipschitz bound each other preimage is at distance <=1/(1-24tau)=25/19<2 from x, hence lies in the same square. All three original sites are therefore retained for this square's triangle partition.

We check that the lifted triple is an actual good short Delaunay face, not just an arbitrary near triple. The contraction proof in ORIGINAL-LOCAL-PHASE-CHARTS shows F(U) contains the entire open disk B(p,r), not only its lattice points: for any z in the disk, x -> z-(F(x)-x) is a contraction of the closed disk Bbar(p,3r/2) into itself. Apply this to the barycenter of the partition triangle. Its unique preimage lies in a face meeting B(p,3r/2); all vertices of that face are in U and map to lattice points, by the path argument of that note. The face maps affinely and invertibly onto a unit elementary triangle (its three rounded edges have unit length and sum zero). The barycenter cannot be on a lattice triangle edge, and the elementary lattice triangles form a planar tiling with disjoint interiors. The image triangle is thus the specified partition triangle. Injectivity identifies the three original preimages with the face vertices. Every face with interior meeting U is good short by the chart theorem.

Within each square retain each lifted triangle once. Different lattice partition triangles are vertex-disjoint, hence so are their original preimages. Different squares have disjoint assigned sites. Every original site except those in squares with no good center or in the grid strip belongs to a retained triangle. This gives at least (n-X)/3 disjoint faces.

## 3. Global strain and arithmetic consequence

The faces just constructed are distinct faces of the original triangulation. All are good short. The earlier strain budget gives sum of their squared-side excesses <=50E. Every such squared excess is nonnegative by original one-separation. At most 50E/delta of the disjoint faces can contain an edge of squared excess >=delta, since each such face alone costs >=delta. Removing those faces proves (1). If A has no exact unit equilateral triangle, each remaining face contains a nonunit edge; choose one per face to obtain the stated matching. If its squared distance equals a/q with integer a and positive integer q, then 0<a/q-1<delta forces 1/q<=a/q-1<delta, hence q>1/delta. This is simultaneous over all q, not a choice of common denominator.

Another conditional exact corollary: if all squared edge distances in the constructed disjoint faces are rational with denominator <=Q and Q*50E < (n-X)/3, then an exact original unit triangle exists. Otherwise one positive edge per triangle costs >=1/Q, contradicting the strain budget. This does not require a global lattice phase.

## 4. Asymptotic parameter choices

Choose the original diameter cover minimally; c<=pi D because every diameter endpoint is on the hull and distinct hull sites are one-separated. Thus E, |V|=O(D) by the earlier Delaunay proof. We have n=Omega(D^2) from strict smaller-diameter triangular-lattice disk averaging, and n=O(D^2) by disjoint half-unit disks inside a ball of radius D+1/2 about any site. For sufficiently large D choose r=D^(1/3) (>=16). Then H=O(D^(5/3)), 16n/r=O(D^(5/3)), and X=O(D^(5/3)). In particular almost all original sites belong to vertex-disjoint good short Delaunay faces.

Taking delta=D^(-2/3) in (1) gives

    t >= n/3 - O(D^(5/3)) = n/3-o(n).

In a triangle-free optimizer each selected edge has 0<s^2-1<D^(-2/3), ruling out every rational denominator <=D^(2/3). Alternatively, for every fixed theta<1/3 choose a sufficiently large absolute K=K(theta) and take delta=K/D. Equation (1) gives t>=theta n for all sufficiently large D, with the stronger O(1/D) gap scale and denominator exclusion q<=D/K. To verify this, let E<=C D and n>=k D^2 for fixed positive constants C,k from the previous budget; then 50E/delta<=50C n/(kK). Choose K so that this ratio is strictly below 1/3-theta and absorb X/(3n)=o(1).

The chart radius is selected here for coverage rather than small absolute displacement; no global phase alignment or exact correspondence between distinct squares is asserted. The new matching density approaches the cardinality ceiling n/3 for disjoint triangles. It is NOT an improvement at the fixed narrow threshold 1+8/D: the K in the O(1/D) statement is uncontrolled relative to that constant, and D^(-2/3) is a wider gap. The original n/14 triangle and n/12 matching results at 1+8/D remain distinct. All results concern original sites; none derives an exact original triangle from a replacement optimizer. The remaining gap is to eliminate arbitrarily small positive strain by an exact global exchange, rigidity, or another arithmetic argument.
