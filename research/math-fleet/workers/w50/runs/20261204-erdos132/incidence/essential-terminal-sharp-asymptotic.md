# Sharp asymptotic coefficient two for an essential dyadic class

Let A be a finite planar set of n distinct sites. Suppose all its squared distances outside one nonempty dyadic class belong to a real subfield F, while its marked squared distances have the form x·4^k with x outside F. Let R count the distinct positive distances occurring in at most n unordered pairs. Then

    R ≥ 2n − O(n^(2/3)).

The implicit constant is absolute. The example at the end shows that no coefficient larger than 2 works asymptotically. The argument below gives the explicit weaker estimate R≥2n−900 n^(2/3) for every n. The earlier bounds (n−1)/6 and n−O(√n) remain preferable for many finite sizes.

## A line carrying nearly all sites

Write D for the number of distinct positive distances. There are fewer than n/2 frequent labels by the unordered pair budget. It suffices to consider R<2n, so D<5n/2. For n≥79 the common-reflection structure from essential-terminal-circle-chords.md applies. The off-axis marked graph is a star or K₂,₂. In a star let l count the leaves. They lie on the same Apollonius circle, with geometrically spaced normal coordinates. The circle chord estimate l(l−1)/720≤D gives l<1+√(1800n). Thus in both cases the number e of off-axis sites satisfies e≤2+√(1800n). Write m=n−e for the number of sites on the reflection axis. We may assume n≥10000, since the explicit bound for smaller n is negative. Then m≥n/2, and e=O(√n).

At any distance there are at most 2e pairs between the axis and its complement. In a star there are at most l pairs among the l concyclic leaves at that distance (a circle of a given radius around a leaf meets their circle at at most two points). For the exceptional possibility that these two circles coincide, their centres would have to coincide, but the leaf centre lies on the leaf circle of positive radius, a contradiction. At most two further pairs join centre and leaves at that distance, by the previously proved marked-level multiplicity bound. In K₂,₂ there are just six off-axis pairs altogether. Thus at most 3e+1 pairs at any one distance involve an off-axis site.

Let q be the number of frequent distances. Each has at least n+1−(3e+1)=m−2e axis pairs. For q specified positive distances, m ordered real sites supply at most qm−q(q+1)/2 pairs, since the site of ascending index i∈{0,…,m−1} has at most min(i,q) predecessors at the specified distances. Here q<n/2≤m. It follows that q≤4e−1 when q>0, and in all cases q≤4e.

## An elementary count for a strictly convex graph

Let B be a finite subset of the real line, |B|=m, and let a finite set S lie in an interval where g is strictly convex or strictly concave and strictly monotone. Suppose both S−B and g(S)−B have at most M points. Then

    |S| ≤ 1 + (32 M^4 / m²)^(1/3).

Put r=|S|−1 and assume r>0. For each of the m² independent shifts by −b and −c, consider the ordered graph points (s−b,g(s)−c) in the product grid (S−B)×(g(S)−B). The r consecutive edges have horizontal index jumps summing to at most M−1 and absolute vertical index jumps summing to at most M−1. At least r/2 of them have both jumps at most 4M/r. There are at most M²(4M/r)² such directed edges in the whole grid because the vertical direction is fixed by monotonicity. Each can occur at most once across all shifts and indices. Indeed, for each fixed horizontal difference h>0, strict convexity or concavity makes g(s+h)−g(s) strictly monotone in s. A directed grid edge therefore determines its original interval [s,s+h] and the two translations uniquely. Comparing the lower and upper counts gives r³m²≤32M⁴. The translated grid construction comes from the open_frontier worker’s W50 argument for overlapping concentric-circle angle spectra. Strict convexity here makes the multiplicity of a directed gap exactly one at most.

## Three nearly disjoint sets of distances

Identify the reflection axis with the real line and let B be its m site coordinates. Let b₀=min B. The positive endpoint distances B−b₀ with zero removed form a set E of m−1 labels. Also |B−B|≤2D+1≤11m.

Take the two off-axis endpoints P,Q of any marked pair, with coordinates (a,h) and (b,k). Their absolute heights differ. To verify this without requiring any coordinate itself to belong to F, take two distinct axis anchors at coordinates b₀,b₁ and write z_i=(projection(i)−b₀)/(b₁−b₀). The two squared distances from i to these anchors are frozen. Their difference shows z_i∈F because (b₁−b₀)²∈F. Thus h²,k² and (a−b)² all belong to F. If h²=k², then hk=±h²∈F and |P−Q|²=(a−b)²+h²+k²−2hk∈F. This contradicts the marked class assumption.

Let E_P and E_Q be the respective unsquared distance sets to the axis sites. Each has at least m/2 elements since a horizontal line meets a circle in at most two points. Put U=1+78m^(2/3), exceeding the convex-graph bound with M=11m. The overlap E∩E_P has cardinal at most 2U, and likewise E∩E_Q. For example a generating axis point t satisfies g(t)=√((t−a)²+h²)∈B−b₀. The function g is strictly convex and monotone on either side of a because h≠0. For the relevant t on either side both S−B and g(S)−B lie in translates of B−B, so the preceding count applies.

For the overlap E_P∩E_Q a generating coordinate t has a partner

    w=b±√((t−a)²+h²−k²) ∈ B.

The constant c=h²−k² is nonzero. On the interior of its real domain the unsigned square root has second derivative c/((t−a)²+c)^(3/2). Each sign, on either side of a, therefore gives a strictly convex or concave monotone branch. Separate the at most two zero-radicand endpoints if c<0. On each of at most four branches the generating arguments S and their images lie in B, so the overlap has cardinal at most 4U+2. Taking the union of E, E_P and E_Q yields D≥2m−3−8U. Removing at most 4e frequent labels gives

    R ≥ 2n−6e−3−8U ≥ 2n−900 n^(2/3).

No small-doubling theorem for a group is required; all of the translated sets in the three applications are contained in a translate of the same ordinary difference set B−B.

## Sharp leading coefficient

Take the m=2s+1 integer axis sites −s,…,s and add P=(0,√2), Q=(0,√3). Their squared distance 5−2√6 is essential over the field Q of all other squared distances and gives a one-level dyadic class. With n=m+2, there are at most m−1 axis distances, s+1 distances from each extra site to the axis, and one more for PQ. Thus R≤D≤2m+1=2n−3. Along this sequence the lower and upper bounds yield R/n→2. Thus coefficient 2 is optimal over the entire family allowing an arbitrary number of marked levels. The matching upper example uses one level. When the number of marked levels itself grows, the ratio R/n tends to infinity, as shown in essential-terminal-many-levels.md.

The proof uses the W50 common-reflection classification and the power-of-four circle bound in essential-terminal-circle-chords.md. It is a conventional result; its full Lean formalization remains pending.
