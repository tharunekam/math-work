# Pinned circles and the parity of a ramified Gram determinant

This is a conventional proof for the ongoing Erdős 132 investigation. It applies to the canonical Euclidean distance-incidence convention of unordered site pairs. The pinned-circle conclusion and its corollaries below have not yet been kernel-checked.

Let A be a finite subset of the Euclidean plane. Fix a positive unit of squared length L such that q(x,y)=|x−y|²/L is rational for every two sites. Choose any noncollinear triple o,u,v in A. Write a=q(u,o), b=q(v,o), c=q(u,v), and G=ab−((a+b−c)/2)². Fix an odd prime p for which the rational valuation v_p(G) is odd. The choice of squared-length unit does not affect the conditions: replacing L by another admissible unit multiplies all labels by the same nonzero rational and G by its square. Differences between valuations of labels are unchanged. Likewise every nondegenerate triangle of the configuration has Gram determinant in the same nonzero rational square class. Indeed the basis u−o,v−o gives every site rational coordinates in this basis: the scalar products with the two basis vectors, divided by L, are rational by polarization of the site distances, and the basis Gram matrix is invertible over Q. A change of two edge vectors multiplies its Gram determinant by the square of their rational coordinate determinant. The file GramDeterminantParity.lean states this square-class change in normalized distance coordinates.

## Three neighbors of one site force an opposite-parity larger valuation

Suppose distinct sites y₁,y₂,y₃ have the same positive squared radius r=q(x,yᵢ) about another site x. Then among their three squared chords B=q(yᵢ,yⱼ) at least one satisfies

    v_p(B)>v_p(r) and v_p(B)−v_p(r) is odd.

For any one such chord, B>0. If x and its two endpoints are collinear, the endpoints lie at the two opposite points of a circle about x, giving B=4r. Otherwise the discriminant of this isosceles triangle is B(4r−B), four times its normalized Gram determinant, so v_p(B(4r−B)) is odd. Put k=v_p(r) and l=v_p(B). If l<k, the ultrametric inequality with unequal valuations gives v_p(4r−B)=l, a contradiction. If l>k, it gives v_p(4r−B)=k, whence l−k is odd as claimed. The remaining case l=k forces v_p(4r−B)>k by the odd valuation of the product and the inequality v_p(4r−B)≥k. Thus unless this chord already has the claimed deeper opposite parity, B/r is p-integral and B/r≡4 modulo p. This congruence also holds for the collinear pair.

If none of the three chords has deeper opposite parity, form the Gram matrix M of the three displacement vectors yᵢ−x, dividing its entries by Lr. Its diagonal entries are 1 and its off-diagonal entries are 1−q(yᵢ,yⱼ)/(2r). Thus M is a rational p-integral matrix reducing to 2I−J over F_p, where J is the all-ones matrix. The integer determinant of this 3×3 matrix is −4, nonzero modulo every odd p, including p=3. However the three original vectors lie in the plane, so det M=0. This proves the assertion.

## Rare lengths

A realized positive distance with more than n=|A| unordered incidences has some site with at least three neighbors at that distance, by degree summation. Therefore every such distance of normalized squared radius r forces a realized normalized squared chord B strictly deeper than r with opposite valuation parity. At any occupied valuation depth k with no deeper opposite-parity depth, every realized distance at k is globally rare.

In particular, if the p-adic valuations of all positive squared-distance labels have a common parity, every site has at most two neighbors at each distance. Every realized distance is rare and

    n−1 ≤ 2 · |rareDistances A|

by counting the other n−1 sites from any one site. This bound also holds without a noncollinearity assumption on collinear sets, since a line meets a circle in at most two points. The preceding local implication needs no restriction on the other depths.

The condition admits p=3, including subsets of a triangular lattice whose normalized Gram determinant has odd 3-adic valuation; the common-parity condition on the chosen subset must still be verified. The general Erdős 132 conjecture remains open.

## A nonlinear family, including the Eisenstein case

Fix an odd prime p and a positive rational D with v_p(D) odd. Suppose T is a finite subset of Q and f:T→Q satisfies

    v_p(D) + 2v_p((f(x)−f(y))/(x−y)) > 0

for each x≠y with f(x)≠f(y). Take the Euclidean sites (x,√D f(x)). For each pair its squared distance factors as (x−y)² times 1+D((f(x)−f(y))/(x−y))², whose second factor is an ordinary p-adic unit. Thus all squared distances have even valuation. Every nondegenerate triangle has Gram determinant equal to D times a rational area square by a two-coordinate expansion. The common-parity theorem applies, and every distance is rare.

For D=p this condition includes every p-adically 1-Lipschitz function f on a finite rational domain, including functions specified only on those sites. In particular it includes every integer polynomial sampled on any finite subset of the integers, since x−y divides f(x)−f(y). This gives n−1≤2R for these families, with arbitrary degrees and coordinate heights, also when p=3. For three noncollinear sites the choice of D specifies an actual square class. When the sites are collinear the same conclusion follows from the two intersections of a line and a circle.
