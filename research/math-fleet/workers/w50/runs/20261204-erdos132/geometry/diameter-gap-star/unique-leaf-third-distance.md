# One diameter leaf: the third distance with a large endpoint degree

Suppose CU is the only diameter pair of a finite plane configuration A. Normalize the second-largest distance to 1 and put D=|CU|. In this note √2<D<√3; the midpoint disk argument handles D≥√3. Assume m₁>n. The conclusion is that the third distance e occurs at most n times whenever at least one of C,U has at least five unit neighbors. No golden-ratio hypothesis is needed.

Fix C as the endpoint with q≥5 neighbors Q, and remove C to get B. The standard visibility argument in visible-arc.md uses only the existence of a single leaf U: all unit spokes of C form a short arc seen from U, and the q−2 strictly intermediate sites F are strictly inside the triangle of U and its two angular extremes P₋,P₊. In B a unit edge has diametral endpoints. Thus those q−2 sites have no unit neighbor in B. The other c=n−q+1 points K have at most c unit edges by the planar diameter bound. Adding q gives the upper bound n+1; abundance forces exactly c unit edges, with every K vertex participating, and all are strict hull vertices. Every shorter distance at a K-vertex has at most two K partners. Indeed the angular directions from such a pin to K lie in one supporting semicircle; a purported middle of three equal-radius partners cannot itself attain the diameter to another point, because one angular extreme is farther by the cosine law.

For either endpoint X=C,U, there are at most two spokes of any radius 0<r<1. To prove this even without assuming a large unit-degree at the opposite endpoint, first note that each endpoint has at least two unit neighbors if m₁>n: with at most one, deletion and the diameter bound would give m₁≤n. The same count just used therefore makes every vertex other than that endpoint and its hidden unit neighbors diametral in the complementary set. Every r-spoke ends at such a vertex. The visibility argument applies to the radius-r arc, since the other endpoint Y has Y·P≥(D²+r²−1)/2>r² in coordinates based at X. Hence a middle of three r-spokes would be hidden, a contradiction.

Write H₋,H₊ for the extreme angular sites of F. Every distance from F to B is ≤e, and a mixed e-contact from F to a point y of K requires |yP₋|=1 or |yP₊|=1, by strict angular monotonicity on Q. No hidden-to-hidden e-pair can then occur. As proved in four-mixed-edges.md, there are at most two nonleaf mixed pairs, one per endpoint P. Each can involve only the matching H extremum. There are at most two mixed pairs from U: the C-circle containing F meets the U-centered e-circle in at most two sites.

## At most three mixed pairs

Normalize angular coordinates so P₋,P₊ have angles −θ,+θ with 0<θ≤π/6. Put α=arccos(D/2) and γ=α−θ. U is in [−γ,γ] and strictly right of the chord line x=cos θ. If it has an e-contact in F, it has a unit edge to P₋ or P₊. In the present range γ>0 because α>π/6≥θ. Reflect so its unit neighbor is P₊ and its angle equals −γ. A strict-left unit neighbor of P₋ is then impossible by intersection of diameter edges in B. All nonleaf unit neighbors of P₋ are strictly left unless θ=π/6 and that neighbor is P₊ itself. When θ<π/6 at most one nonleaf mixed pair is therefore possible alongside a leaf pair.

Suppose four mixed pairs occurred. Thus θ=π/6; U touches both H₋,H₊ at e, so the midpoint of their angles is −γ. The opposite nonleaf contributor at P₋ is P₊ itself, paired with H₋. The unit neighbor Y of P₊ contributing with H₊ is reflected from U across line P₊H₊. The reference-chord calculation in five-spoke-closure.md applies with no need for a second diameter leaf: put t=arg H₊ and t₀=σ−θ, where −π/2+σ is the direction P₊U. A strictly left Y implies −γ<t<t₀, and comparison on the C-unit circle gives

    e=|U−H₊| < |U−T| = |U−P₋| < 1,

where T is the site on the circle of argument t₀, whether or not it belongs to A. Thus Y=P₋. Since H₋P₊ and H₊P₋ both have length e, their angular midpoint is 0. It cannot also be −γ<0. This rules out four mixed pairs.

## Counting the third distance

If there are at most two mixed pairs, then mₑ≤c+2+2=c+4≤n. If there are three, at least one touches U. That endpoint has at most two e-spokes in the entire set, so it cannot have degree two at distance e within K. Since every K vertex has e-degree at most two, the core has at most c−1 such pairs. This gives mₑ≤(c−1)+2+3=c+4≤n.

For two endpoints each with four unit neighbors, the bound of three mixed pairs is available at each end by the same argument: the hidden set has two sites, enough for every use of two distinct H endpoints. Their two-sided count is separate. In that count a pair joining the hidden sets of the two ends cannot have length e: a hidden site for U has exactly one unit neighbor U, whereas an e-contact with the C-hidden set would make it unit to a C unit neighbor different from U.

This is an ordinary geometric proof. The source TwoLeafTransfer.lean in the sibling two-leaf-transfer directory implements the equilateral reference chord equalities and the uniqueness of a left contact for the four-mixed two-leaf case. It does not yet implement the arc, angle, core-saturation or multiplicity arguments in full.
