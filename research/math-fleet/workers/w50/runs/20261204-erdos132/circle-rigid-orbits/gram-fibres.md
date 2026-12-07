# The actual six-measurement fibre has size at most 75

Keep the notation of the sibling proof. For the counterclockwise cyclic core triples counted there, the bounded fibre 4374 can be replaced by 75. Consequently

    m⁵ K ≤ 400,900,800 (D+1)⁶    for m≥24.

For a collection of ordered observer pairs disjoint from the core, with one per direct rotation class, the coefficient is 200,450,400 because no invalid starts must be removed.

Translate o to 0. For noncollinear observers p,q set P=p·p, Q=q·q, T=p·q, and G=PQ−T²>0. For each pair of squared input labels (xᵢ,yᵢ) define Uᵢ=r²+P−xᵢ and Vᵢ=r²+Q−yᵢ. Thus Uᵢ=2p·bᵢ and Vᵢ=2q·bᵢ. The squared core norm condition gives the three cubic equations in P,Q,T,

    Q Uᵢ² − 2T UᵢVᵢ + P Vᵢ² = 4r²(PQ−T²).

Every admissible triple (P,Q,T) is an isolated real point of their common zero set in three dimensions. To see why, work on the open neighborhood P>0 and G>0. The frame p=(√P,0), q=(T/√P,√(Q−T²/P)) varies continuously with these parameters. The two linear dot-product conditions uniquely reconstruct each bᵢ continuously. Its norm is r by the cubic equation. If the original sign of the observer determinant is negative use the reflected frame. Pairwise distinctness holds on a neighborhood of the admissible solution. By semialgebraic curve selection a nonisolated solution would yield a nonconstant continuous variation in the observer Gram triple which preserves every one of the nine K₃,₃ bars. The positive core radius allows us to rotate each framework continuously to fix b₁=(r,0) as well. This would be a genuine flex, contradicting the Dixon classification as in README.md.

Milnor's theorem in three dimensions with degrees at most 3 gives at most 3(2·3−1)²=75 such isolated Gram triples. For any fixed Gram triple, the two possible orientations of the observer frame are mirrors. The measured triples determine the sign: the determinant of the two grid differences equals four times det(p,q) times det(b₂−b₁,b₃−b₁). The latter factor is strictly positive for three distinct points in counterclockwise cyclic order. After selecting that orientation, the dot measurements determine every core coordinate. As in README.md this determines the actual observer-pair representative and cyclic start.

For parallel or antiparallel observers write q=λp. Both observers are noncentral and distinct, so λ≠0,1. Their squared-distance row pairs obey

    y = λx + (1−λ)r² + λ(λ−1)P.

At least two of the x labels differ since a positive circle and a circle centered at p≠0 meet in at most two points. Their slope fixes λ, and then the intercept fixes P. Hence there is only one observer-pair rotation class. For its single chosen representative, the first-core distance to p fixes at most two sites, and each first site fixes a unique cyclic start. In this case there are at most two preimages. The measured grid triples are collinear exactly in this case, by the determinant identity and the core's noncollinearity, so the final cap is the maximum of 75 and 2. The explicit doubled fibre in double-realization.json demonstrates that a bound of one would fail even with four distinct observer radii.

The isolated-fibre and sextic counting statements here are conventional mathematics relying on the precise published classification and real component theorem cited in README.md. The separate Lean component certifies the finite packing implication and coordinate identities when its explicit geometric hypotheses are supplied.

The supplementary integer-coordinate replay checked 135,360 cubic and reconstruction evaluations, 4,286,400 cyclic core triangle orientations, and 273,600 collinear measured triples. The five pure real-coordinate Lean statements are in CircleOrbitGram.lean; they do not assume either external rigidity theorem.
