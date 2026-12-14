# Uniform compact-core obstruction, including monochromatic cores (research only)

Let E=Z[omega] with omega²+omega+1=0 and N(z)=|z|². Suppose finite disjoint nonempty A,B in E, W=A union B, all points in |z|<=C T, and W contains every nonzero lattice point of |z|<r T, where C,r>0 are fixed and T grows. Then the actual mixed squared-distance palette satisfies K >>_(C,r) T²/sqrt(log T), independent of the relative color sizes. This requires actual coverage of the punctured core, not merely positive density. In particular, if W is the punctured full principal transversal of norm P with radius R<=c sqrt(P), any fixed c<1, put T=sqrt(P) and r=1-c. The preceding inner-core inclusion applies. This removes the earlier c<0.629 restriction, and does not require balanced or antipodal colors. The constant depends on the geometry but not on the color ratio.

## Case 1: the smaller core contains both colors

Take inner nonzero lattice points |z|<rT/2. If both colors occur, the previous generation's split-only path lemma applies with rho=rT/2 and L<(rT/4)^2. All intermediate vertices lie within |z|<rT, and the zero bypass also remains inside. Along the path between opposite colors there is an actual mixed pair at squared length L. Every such positive split-only L is therefore attained. The prior generation proved S(X)>>X/sqrt(log X) for split-only integers by decomposing all Eisenstein norms and applying the fixed-form Bernays estimate. This proves the bound with a constant depending on r.

## Case 2: the smaller core is monochromatic

For all large T the smaller core is nonempty. Without loss all its nonzero points are in A. Choose any y in B. Then rT/2<=|y|<=CT. Write R=rT/2, s=|y|, so R<=s. We show that the distances from this single pin to the monochromatic disk alone have the required order, even if the pin varies arbitrarily with T.

The norm-one elements of Q(omega) are dense on the Euclidean unit circle: (1+t sqrt(-3))/(1-t sqrt(-3)) for rational t parametrizes a dense subset (missing at most the limiting point -1). By compactness choose a finite angular net of rotations u_j in Q(omega), with chordal error <=r/(16(C+r)) to any unit direction. Choose a common positive integer D with q_j=D u_j in E. Every q_j has norm D². The net and D depend only on C,r, not on T or y. In particular for any nonzero w in E, one of q_j w has its direction within the same chordal error of -y/|y|.

For each represented positive integer m with (s-R/4)^2/D² <= m <= (s+R/4)^2/D² choose a lattice vector w of norm m. Let v=q_j w for the rotation aimed at -y. Then |v| is within R/4 of s, and by the triangle inequality
|v+y| <= R/4+(s+R/4)r/(16(C+r)) <= R/4+rT/16 < R.
Thus x=y+v lies in the monochromatic smaller disk. If x=0 discard its label (at most one value D²m=N(y)). Otherwise x in A, so D²m is an actual mixed distance from y. The integer labels D²m are distinct as m varies.

The interval in m has length s R/D² >= R²/D² = r² T²/(4D²); its endpoints divided by T² are bounded above and bounded away from zero by constants depending on r,C,D. The fixed-form Bernays estimate B(X)~b X/sqrt(log X) gives uniformly in these endpoints B(U)-B(L) >> T²/sqrt(log T): for x in a compact positive multiple of T² the relative asymptotic error tends to zero uniformly (by the definition of an asymptotic), and sqrt(log x)/sqrt(log T²) tends to one uniformly. A bounded endpoint error and the possible one discarded label do not affect the estimate. This uses no angular distribution theorem or uniform-in-discriminant estimate.

## Consequence and limits

For a full principal transversal W0 of norm P, containing zero, with |z|<=c sqrt(P), c<1, any point |x|<(1-c)sqrt(P) has its unique congruent representative in W0 equal to x: otherwise |x-z|>=sqrt(P) by divisibility, contradicting the triangle inequality. Hence W0 minus zero satisfies the hypotheses. The lower bound is uniform over every partition into two nonempty colors, including accuracy-dependent imbalance, provided the radius constant c is fixed and every nonzero core point is assigned a color. It does NOT exclude sparse masks deleting core points, c tending to 1, or large-radius transversals. For those, the present finite experiments make no asymptotic claim.

Source for fixed-form norm count: Moree–Osburn, Two-dimensional lattices with few distances, https://arxiv.org/abs/math/0604163. The split-only estimate and Steinitz path are in the preceding COLOR-EQUATIONS.md. Ordinary mathematical proof, not a kernel proof. No historical novelty claim.

## Finite results

Exact integer bipartite matching between the two residue maps a+b*root mod P and a+b*(-1-root) mod P, reserving zero. Five products P=91,133,217,247,1729, five radius/order variants each, plus a half-density subset of each matched nonzero union, give 50 configurations. A four-order greedy component-subset-sum search colors each union in equal parts. The selected complete palettes were separately enumerated in doubled Cartesian coordinates, then the saved witnesses were replayed in Eisenstein coefficients with independent set enumeration and residue checks. No necessary-condition palette is substituted. Full punctured matches are complete transversals; half masks are only injective in both residue maps. All palettes are primitive. Annular masks deliberately delete the core, so the theorem does not apply.

For P=133, n=66, compact matching attains 37 labels (previous checkpoint 40). For P=1729, n=864, new compact algorithm attains 399, worse than previous 366; best annular full match attains 1308. At n=432 the compact half mask attains 196, best annular half mask 555. The parameters are finite and controls not radius matched; the search is heuristic rather than globally optimal. No asymptotic improvement.
