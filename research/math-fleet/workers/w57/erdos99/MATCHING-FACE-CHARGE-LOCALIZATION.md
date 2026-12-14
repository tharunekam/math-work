# Original near matching localized by the short-face Euler charge

2026-12-14; supporting written mathematics, not kernel verified or independently reviewed. Links ALL-NEAR-DIAGONAL-REFILL.md (ba8fefca5af249433fad86e50c22d9c7b44c0a7c) and RHOMBUS-TRACK-INTERSECTION-BOUND.md. The inequalities here are valid for any original triangle-free one-separated configuration with D>=160 and any connected induced unit-contact skeleton S whose bounded faces are simple convex polygons. The original canonical skeleton is the intended conditional application.

## 1. Planarity even among all near edges

Put L=1+8/D<=21/20. Two segments of lengths <=L on four distinct original sites cannot cross. If they meet at x, choose independent random endpoints of each segment with expectations x using their barycentric weights. Their expected squared distance is the sum of their variances, at most (L^2+L^2)/4=L^2/2<1. This contradicts one-separation of every cross pair. Segments of length <2 contain no third original site, so endpoint/interior intersections are impossible too. In particular every strictly nonunit near edge lies in the closure of one original contact face, with its open segment in the open face, and the near diagonals localized to a bounded face are pairwise noncrossing. This is the same variance argument as the earlier short-edge localization, extended to pairs of near edges.

## 2. Sharp noncrossing matching capacity in a polygon

A noncrossing matching of diagonals of a strictly convex ell-gon contains at most floor((ell-2)/2) edges. To prove this if there is at least one matched diagonal, take any such chord ab. Both open circular boundary arcs between a,b contain at least one vertex (it is a diagonal). No vertex strictly on one arc can be matched to a vertex strictly on the other arc, as the joining chord would cross ab; neither can it be matched to a or b because those are already paired. Each arc therefore contains at least one unmatched vertex. Otherwise its entire vertex interval would admit a perfect noncrossing matching by diagonals: choose a chord with the fewest vertices between its endpoints within this interval. If it has an intervening vertex, those intervening vertices must pair internally to avoid crossing and reuse of endpoints, contradicting minimality. If it has no intervening vertex its endpoints are consecutive original polygon vertices, not a diagonal. Both contradictions prove the assertion. The empty matching case is immediate. This bound is sharp as a combinatorial bound (nested diagonals with two unmatched vertices), not claimed sharp for the near-length restriction.

In particular for an old bounded unit face F of the skeleton, at most 1 such edge lies in a pentagon, at most 2 in a hexagon, and at most floor((ell_F-2)/2) in a larger face. All matching edges with both endpoints in S are diagonals if localized to a bounded face: every boundary side is unit. In a rhombus at most one near diagonal occurs, since its long diagonal is >=sqrt(2)>L.

## 3. Quantitative interface with the verified original matching

Let m be the full original near nonunit matching size, f=|A\S|, b the length of the outer contact boundary walk (including bridge incidences), and Q_short the sum of (ell_F-4) over original bounded faces with ell_F=5,6. Let m_4 be the number of matching edges localized to rhombi, and K the number with both endpoints in S localized to old bounded unit faces of length >=7. Count all matching edges with at least one mobile endpoint as exceptions: there are at most f by disjointness. For the remaining skeleton-skeleton edges localized to the unbounded face, both endpoints occur on the outer boundary walk. There are at most floor(b/2) such edges, since the number of distinct vertices on that walk is <=b. The short nonrhombic bounded faces absorb at most Q_short edges by section 2. All other matching edges count in m_4 or K. Hence
    m_4 + K >= m - f - floor(b/2) - Q_short.
This is an exact localization dichotomy. In particular whenever the right-hand side is positive, either the common near-rhombus phase-cut mechanism or the positive long-face refill credits must account for that many edges in total. One need not assume that all near matching endpoints lie in the skeleton.

Write Q=sum_F(ell_F-4) over old bounded faces. Since floor((ell-2)/2)<=ell-4 for every integer ell>=5, the complete nonrhombic bounded-face contribution with both endpoints in S is <=Q. Thus
    m_4 >= m - f - floor(b/2) - Q.
Combining with the new track intersection inequalities gives two necessary conditions:
    m <= f+floor(b/2)+Q+(b+5Q)^2/16,
    m <= f+floor(b/2)+Q+D(b+5Q)/(2 sqrt(3)).
For the independently verified original optimizer matching m>n/19, substitute this strict lower bound. In particular an attempt that makes f, b and Q simultaneously o(D) cannot be valid for large n with n of order D^2. The latter condition is not established, and in fact a convex skeleton of diameter D already forces b>=2D. These inequalities are not claimed to improve that perimeter lower bound unconditionally; their use is to relate actual matching localization, defect budgets, and the two distinct proof routes.

Similarly for a family of t disjoint original near triangles, an entire triangle with no mobile vertex lies in a single face (the near-triangle localization proof in RHOMBUS-TRACK-DEFECTS.md). Each such triangle localized to a bounded face uses three distinct boundary vertices. Therefore with t_4 and t_long the counts in rhombi and long bounded unit faces, respectively,
    t_4+t_long >= t-f-floor(b/3)-Q_short.
Under the additional original-optimality and n>=23801 hypotheses, t>n/14 is the independently verified stronger near-triangle packing, whereas the arithmetic matching statement m>n/19 has its own cutoff and receipt. Do not identify their counts or assert a denominator result for the n/14 family without checking the precise existing interface.

## 4. Scope

The inequalities are about original coordinates and the original selected matching, not about any replacement or near-lattice completion. They do not establish bounds on f, Q_short, or the exterior contact walk b. In particular the nonunit edges may all remain in rhombi with angular closure/diameter obstructions, or mobile populations may absorb most of the matching. The original universal exact-triangle root remains open. No new formal verification is claimed here.
