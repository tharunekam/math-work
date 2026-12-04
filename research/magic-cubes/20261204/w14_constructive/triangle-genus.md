# Five elliptic projections of the shared triangle surface

Let A=39331, B=980317, C=191611 and d=ABC=7387916188140397. A column with three nonzero rational cube roots can be scaled to (1,r,s). The surface studied here requires

    r³−1=A u³,   s³−1=B v³,   s³−r³=C w³.

Work on the open locus where the three cube roots are nonzero and pairwise distinct. For every smooth geometrically integral curve over Q that gives a nonconstant family in this locus, the genus is at least five. If one of the five elliptic projections below is constant the genus is at least ten. If the two weighted projections are nonconstant and linearly dependent up to translation over Q, the genus is at least seven. These are statements about varying families with these three fixed classes. They allow isolated rational triangles and grids.

## The five maps

The three ratios r,s,s/r yield ordinary Fermat points on E_j:y²=x³−432j², for j=A,B,C. Indeed the ratio of the larger signed root to the smaller one, in the convention U³−V³=j, is (y+36j)/(y−36j). The images are determined by these ratios over Q because rational cube roots are single valued.

Put h=(s³−r³)/(s³−1) and k=h/r³. The two weighted points P,H on E:y²=x³+16d² have b(P)=h, b(H)=k, with b=(y+4d)/(8d). The formula h(1−h)=d(uw/(Bv²))³ gives explicit coordinates for P, using x=−4d·uw/(Bv²), y=4d(2h−1). For H, use k(1−k)=h(1−h)s³/r⁶. In particular the first two equations below hold in the rational function field of every such family:

    [y(P)+4d]=[y(H)+4d]=[8AC²],       y(H)−y(P)=−8(AC)²(uw/(rv))³.

Brackets denote Q(Curve)*/Q(Curve)*³. The first displayed class and that of the rational flex T=(0,4d), namely [8d], are independent. At a prime dividing B only the flex class has nonzero valuation. At a prime dividing A the first class has nonzero valuation. Rational constants retain their cube classes in the function field of a geometrically integral curve over Q, since Q is algebraically closed therein.

If one ordinary ratio is fixed, relabel the three rows and write r as the fixed value. The family then contains the geometric function field of

    v³=(s³−1)/B,       w³=(s³−r³)/C.

There are six distinct branch points on the s-line. The two cube classes are independent because their zero sets are disjoint. The resulting degree-nine cover has genus ten by Riemann–Hurwitz. Fixing h gives r³=(1−h)s³+h together with v³=(s³−1)/B. Their zero sets again have six distinct elements, so genus is ten. Simultaneously replacing r,s by their inverses takes h to k and acts on the surface since pairwise difference classes are preserved. This also handles a constant k. On the nondegenerate locus, fixing two ordinary ratios fixes the whole triangle.

At good primes p=19,43,61 the Frobenius traces of E_A,E_B,E_C,E respectively are

| p | E_A | E_B | E_C | E |
|---:|---:|---:|---:|---:|
| 19 | −7 | −7 | −1 | −1 |
| 43 | 5 | −13 | −13 | −13 |
| 61 | −13 | −13 | −13 | −1 |

The trace columns differ pairwise, which rules out every Q-isogeny among these four curves. Four nonconstant maps from a curve to these four isogeny classes therefore require at least four dimensions in its Jacobian over Q.

## Dependent weighted maps

Suppose both P,H vary and there is a nontrivial integral linear relation between their maps modulo constants. Over the algebraic closure their joint image in E×E is a translate of a one-dimensional subgroup. It can be parametrized by W on E itself as

    P=[m]W+P*,       H=[n]W+H*,       gcd(m,n)=1,       mn≠0.

Indeed, after division by the greatest common divisor a primitive relation cuts out a connected elliptic subgroup, since a unimodular integer matrix carries it into a coordinate factor. A translation then gives the stated form. The original parameter curve maps to this image with the same two projected functions. Its geometric function field contains a cube root of F=y(H)−y(P), by the explicit formula above.

Let ρ(x,y)=(ωx,y), with ω a primitive cube root of unity. Equal finite ordinates satisfy H=ρʲP for precisely one j in {0,1,2} unless P=H is a flex fixed by ρ. For m≠n the degrees of these three equalizer isogenies are

    (n−m)²,   n²+mn+m²,   n²+mn+m².

Their total is 3(m²+n²). At any point with P not fixed by ρ these equalities give simple zeros of F, because the ordinate map is unramified there and the differential of [n]−ρʲ[m] is nonzero. Where P=H is fixed by ρ all three equalizers coincide. There are at most three such parameters: each fixed target flex, including O, has at most one common preimage since gcd(m,n)=1. Thus for |m|≠|n| the number of simple zeros is at least 3(m²+n²−3)≥6.

If n=m, then |m|=1 and H=P+Q for a nonzero constant Q. The j=1,2 equalizers each have three elements and are disjoint; a common flex would force Q=O. This gives six simple zeros. If n=−m, then |m|=1 and H=−P+Q. The constant Q is rational since P+H is defined over Q. The cubic-descent class of Q equals [8AC²]² and lies outside the flex subgroup, by the independence computation. Hence Q cannot be fixed by ρ. No fiber with P=H a flex is possible, since that would make Q twice that flex. The three equalizers again give six simple zeros.

At least six simple zeros force a nontrivial cyclic degree-three radical cover of E with at least six branch points. Riemann–Hurwitz gives genus at least seven. The original parameter curve dominates it.

Finally, if the genus were at most four, all five maps would have to vary by the genus-ten argument. The four nonisogenous elliptic images would use the whole Jacobian in genus four. The weighted curve would occur with multiplicity one. Every Q-endomorphism of E is integral multiplication (complex conjugation fixes only Z inside the geometric CM order). The two weighted maps would consequently satisfy a nontrivial integral relation modulo constants. This contradicts the genus-seven bound and proves the genus-five lower bound.
