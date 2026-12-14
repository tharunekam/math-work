# Near-rhombus angular cycles and one common phase cut

2026-12-14; w57 supporting checkpoint. Written geometry and finite combinatorics only, not a kernel claim. Independent of the pairwise intersection proof in RHOMBUS-TRACK-INTERSECTION-BOUND.md, except for using the original track inventory for its application.

Let D>=160 and L=1+8/D<=21/20. A triangle-free unit rhombus is called near when its short diagonal d belongs to (1,L]. Let alpha=pi/3. Its two unoriented side directions lie on R/(pi Z); their acute line angle is alpha+delta where
    0 < delta = 2 asin(d/2)-pi/3 < (6/5)(d-1) <= 48/(5D).
The derivative of 2 asin(x/2) is 1/sqrt(1-x^2/4), strictly below 6/5 throughout [1,21/20]: at the upper endpoint 1-x^2/4 >=1159/1600>25/36. In particular alpha+delta<pi/2.

For each chosen near rhombus orient the pair of its unoriented side directions from the line at angle theta to the line at theta+alpha+delta modulo pi. This orientation is unique, because alpha+delta<pi/2. Build a directed multigraph on the original unoriented direction labels, one arc per chosen rhombus, permitting multiple arcs from different rhombi. Alternatively use original track labels (each with its own fixed direction), and put one arc per near crossing. All arguments below work for either graph. No lattice or chart approximation is used.

## 1. Directed cycles are macroscopic and consume definite excess

If a directed cycle of k arcs has individual excesses delta_i, the directed angle increments add to an integer multiple j*pi:
    sum delta_i = j*pi-k*pi/3 >0.
The right side is a positive integer multiple of pi/3, so
    sum delta_i >= pi/3,
    sum (d_i-1) > 5*pi/18,
    k > 5*pi*D/144.
If k is a multiple of 3, the first lower bound improves to pi, and the other two improve by a factor of 3. These statements hold for simple directed cycles, and hence if there are at most floor(5*pi*D/144) distinct original line labels in the chosen family, the direction multigraph is acyclic. In the track graph any directed cycle uses that many distinct tracks; in the direction graph it uses that many distinct direction lines. A long undirected odd cycle need not obey this bound, because some arcs may be traversed backwards.

For a finite DAG, topologically order its vertices and give each line a real angular velocity strictly DECREASING along all its arcs. For sufficiently small positive time, the directed angular gap in each near rhombus strictly decreases while staying strictly above pi/3. Every individual trial rhombus thus remains unit-sided and one-separated. This is only an angular compatibility statement; independent angular changes need not integrate to a displacement of the original graph.

## 2. A single phase cut discards only O(D) of a quadratic matching

The preceding condition on the number of lines is unnecessary if a few near rhombi may be excepted. Reduce angles modulo alpha (rather than pi), and choose a cut c in [0,alpha). Define the phase of a line by
    r_c(theta) = (theta-c) mod alpha in [0,alpha).
This is well-defined on unoriented directions because pi=3alpha. An oriented near arc increases phase by delta modulo alpha, and crosses the cut if the phase wraps. Since 0<delta<alpha, the measure of cut positions for which this particular arc wraps is exactly delta. For a finite multiset E of near rhombi, integrating the number W(c) of wrapping arcs over c gives
    (1/alpha) integral W(c) dc = (1/alpha) sum_(e in E) delta_e.
Thus some cut (avoiding the finitely many endpoint phases) has
    W(c) <= floor((3/pi) sum delta_e)
         <= floor((144/(5*pi*D)) |E|).
The integer conclusion follows by partitioning the circle into open intervals between endpoint phases, on which W is constant. Deleting the wrapping arcs gives an acyclic graph: every retained arc has strictly increasing real phase in [0,alpha). In particular the bound also gives a feedback-arc set for the entire chosen near-rhombus graph. It does not require direction or track multiplicities to be bounded.

For a fixed such cut use the explicit common angular velocity
    v(theta)=-r_c(theta).
With real lifts of each original line, set theta(t)=theta+t*v(theta), for sufficiently small positive t. For an unwrapped arc its directed new gap is exactly alpha+(1-t)*delta. For a wrapped arc it is alpha+delta+t*(alpha-delta). All original rhombus angles are strictly separated from pi/3 and 2pi/3, so for sufficiently small t every original unit rhombus remains one-separated, including rhombi outside E. This is an exact formula, not a first-order angular approximation. All but W chosen short diagonals contract toward length 1 simultaneously at the level of these angle variables.

In the verified matching with m>n/19 edges, let m_4<=m be the number that are short diagonals of original rhombic faces (each such edge identifies a unique rhombus). Then E can be this set of m_4 rhombi. The number of exceptions is at most floor(144*m_4/(5*pi*D)). The fraction is less than 10/D. The O(D) assertion follows for any one-separated set by disjoint half-unit disks: area of their union is m_sites*pi/4, and its diameter <=D+1, hence n<= (D+1)^2 by the isodiametric inequality. In particular m_4<=n/2 <=(D+1)^2/2, so W <= 72*(D+1)^2/(5*pi*D). The prior positive-density matching does not by itself imply that m_4 is a positive fraction of m.

## 3. Exact graph-integration interface, with no hidden global deformation claim

For a connected original unit-contact plane graph, assign the changed vector to each oriented edge according to its original line angle, preserving its original choice of sign and unit length. In the preceding phase deformation this assignment is globally consistent on every occurrence of a direction. Opposite edges of every rhombus remain opposite, so the vector sum around that face is identically zero. A vertex-coordinate realization preserving these vectors exists if and only if the vector sum along every closed walk is zero. Necessity is telescoping. For sufficiency, fix the root vertex and define each new position as the sum along an arbitrary path from the root; the condition gives path-independence.

Equivalently it suffices to check the vector sum along the boundary walks of all bounded faces of the finite connected plane graph: any simple cycle is the oriented sum of the bounded face boundaries inside it, with internal edges canceling, and a general closed walk decomposes into simple cycles and backtracks. Thus in the phase-cut construction only nonrhombic bounded faces need to be checked. For a face of walk length ell, the magnitude of its residual vector is at most t*alpha*ell, by the triangle inequality and |exp(i h)-1|<=|h|. This is an upper bound, not a vanishing theorem. Even if all such residuals vanish, the diameter differences must still be checked: all original nonunit and nondiameter constraints have finite strict slack, but the active diameter edges need not shorten under the angle motion. The same caution applies to cross-component contacts and retained original mobile sites.

This isolates two explicit obstructions to using near-rhombus angular contraction for Erdős 99: closing the actual nonrhombic face vectors, and obtaining strict shortening of every original active diameter chord. Neither is proved here. The root remains open. No new optimizer is identified with the original one, and no exact triangle or upstream submission is claimed.
