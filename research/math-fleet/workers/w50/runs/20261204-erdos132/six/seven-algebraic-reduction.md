# A four-site reduction for seven points

This ordinary reduction supplies a finite list of possible algebraic scales for a hypothetical seven-site failure of the two-rare-distances assertion. No search of the list or seven-site Lean proof is included.

Seven sites yield 21 unordered pairs. A frequent class contains at least eight edges. There are at most two frequent classes. If there is at most one rare class, at most three distances occur. The known fact that six planar sites require at least three distances rules out the case of at most two distances. Alternatively, apply the five-site cycle property and the two-completions obstruction to any six of the sites. Thus exactly three distances occur, two frequent and one rare. The graph C of the rare distance has between one and five edges.

## Four sites avoid the rare length

Unless there are four independent vertices of C, the complement is a K₄-free graph on seven vertices with at least 16 edges. The equality case of Turán's theorem gives the complete tripartite graph with parts of sizes 3,2,2: its edge count is 3·2+3·2+2·2=16, the maximum possible. Consequently C must be the disjoint union of a triangle and two independent edges covering the other four vertices.

This exceptional graph is impossible geometrically, even without using the diameter theorem. Let the equilateral triangle have centroid O, and express its three vertices as vectors u₁,u₂,u₃ based at O. Write R>0 for their common norm. The sum of the vectors is zero, and each scalar product between two different vectors is −R²/2. Write A,B for the two distinct frequent squared distances. Each of the other four sites has only squared distances A,B to the three vertices, because all rare edges have already been specified by C.

A site equidistant to all three triangle vertices is O. For any other site z, two distances are equal and the third, indexed by i, is different. The perpendicular bisector of the other two vertices is the line through O and u_i, so z=t u_i for a nonzero real t. Its squared distance to u_i is R²(t−1)², and its squared distance to either other vertex is R²(t²+t+1). Their difference is −3R²t. Therefore every such z has the same |t|, determined by |A−B|. Its mean squared distance to the three vertices is R²(t²+1), which is also fixed. The two possible mean values (2A+B)/3 and (A+2B)/3 are different, so the value of the exceptional distance and the sign of t are the same at all noncentral sites. There are at most three such sites, namely t u₁,t u₂,t u₃ for one common t. Four distinct additional sites must therefore be exactly these three and O. Every perfect matching on these four sites contains one spoke of length |t|R and one outer edge of length √3|t|R. The two edges have distinct lengths, contrary to the two independent rare edges required in C.

There is accordingly a four-site subset realizing only the two frequent distances. It cannot be collinear, since four ordered collinear sites give three different positive distances from the leftmost site.

## Four possible frequent ratios

Normalize the smaller frequent squared distance to 1 and denote the larger one by x>1. The four anchor sites have all six squared lengths in {1,x}. Their planar Gram determinant vanishes. The 64-entry determinant identity in FiveCore.lean, theorem shape_eq, already verifies the complete set of possible factorizations. After discarding nonzero factors at x>1, their only possible roots there satisfy one of

    x−2=0,   x−3=0,   x²−4x+1=0,   x²−3x+1=0.

In particular

    x ∈ {2, 3, 2+√3, (3+√5)/2}.

The alternative linear factors 3x−1 and 2x−1 have no roots above 1. Both roots omitted from the two quadratics are below 1. This step only uses the existing four-site table.

## Bounding the third algebraic degree without enumerating seven-site configurations

Take a noncollinear ordered triple from the four anchor sites, translate the first to 0, and call the other two vectors v,w. Their 2×2 Gram matrix H is positive definite with entries in ℚ(x), since 2⟨v,w⟩=|v|²+|w|²−|v−w|². Let y be the third, rare squared distance. For any site z outside the triple, write D₀,D₁,D₂ for its squared distances to 0,v,w, respectively. Each is in {1,x,y}. The coordinate vector c of z in the basis (v,w) satisfies

    c = H⁻¹ h,    h=((D₀+H₁₁−D₁)/2, (D₀+H₂₂−D₂)/2)ᵀ,
    hᵀ H⁻¹ h − D₀ = 0.

For a code (D₀,D₁,D₂) using y in some but not all positions, the linear coefficient of y in h is a nonzero vector. Since H⁻¹ is positive definite, the final equation has a strictly positive quadratic coefficient, so it is a genuine quadratic over ℚ(x). For the code (y,y,y) the vector h is constant and the equation is linear with coefficient −1. Thus any y-coded edge incident to the triple determines y from one of finitely many nonzero quadratics or linears over ℚ(x).

If no y-edge is incident to the triple, all four remaining sites have one of at most 2³=8 codes using 1 and x alone. Each such code specifies at most one site. Some pair of the remaining sites realizes y, since y is realized. Its squared distance is computed in the Gram matrix H from two of those coordinate vectors over ℚ(x), and lies in ℚ(x). In both cases one obtains [ℚ(x,y):ℚ]≤4.

For a fixed x and the three anchor-triangle labels, at most 3³−2³=19 anchor codes contain y, each giving at most two possible real values. In the case avoiding y at the three anchors there are at most binom(8,2)=28 pairwise candidate squares. The combined upper bound is therefore 66 third-length candidates per fixed x and triangle labeling. Once x and y are given, each of the remaining four sites must have a different one of at most 27 codes, since distances to three noncollinear anchors determine a site. These bounds give a finite exact reduction with explicit coordinate arithmetic; they do not certify the outcomes of the remaining finite checks.
