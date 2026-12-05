# Affine abscissas on the two-pair-mark conic

Take distinct nonzero rational labels k₁,k₂,k₃ for the square anchor, and let d vary. The coefficients are (d−kᵢ)/kᵢ². Write xᵢ=Σⱼ≠ᵢ kⱼ and hᵢ=kᵢ−kᵢ²/xᵢ when xᵢ≠0. Work over the biquadratic field Q(d)(√(xᵢ(d−hᵢ)),√(xⱼ(d−hⱼ))) for two distinct positive pair marks, and suppose xᵢ/xⱼ is nonsquare. These are the two singleton square conditions behind a genuinely varying positive-integer Pell family. Assume the family has a positive specialization with both markings.

Among positive constant marks and nonconstant affine abscissas R=p d+q in Q[d], the two specified pair marks and 4d are the only ones producing a square identically and giving positive integral marks on a primitive distinct positive coefficient triple. There can also be a harmonic section that fails integrality at every such specialization. Isolated specializations and abscissas that themselves involve the square roots are outside this assertion.

For R=p d+q let Gₖ=k²+(d−k)R. The cubic product differs from the product of the three Gₖ by a rational square. The kernel of the map from Q(d) squareclasses to the biquadratic extension consists of the four products of the two defining classes. This follows by applying the quadratic extension square criterion twice, or by the three quadratic subfields. The two branch places are distinct: for labels a,b,c the difference hₐ−h_b is (a−b)(c²−a²−b²)/((a+c)(b+c)). If c²=a²+b², the ratio (b+c)/(a+c) equals (a+b+c)²/[2(a+c)²]. It represents the nonsquare class 2, so simultaneous rational singleton squares at those identical branch places are impossible for positive coefficients and marks.

For a constant R>0, the three linear Gₖ have three distinct finite zeros unless R is a pair sum. This exceeds the two allowed finite branch places. At a third pair sum a repeated root cancels, leaving its singleton. To have a square it would have to share its branch with one of the two known singletons and have the same squareclass of leading coefficient, ruled out by the preceding identity. This proves the constant claim.

For p≠0 the degree-six product has even degree, so the permissible twists are the trivial class and the product of the two branch classes. A common root of Gₐ,G_b occurs only at d_ab=ab/(a+b) with R(d_ab)=a+b, as follows by subtraction. A zero sum a+b gives no common root. Distinct pairs have distinct collision places, and no three Gₖ have a common zero. Each Gₖ either has a double root or two simple roots. Its discriminant is (q+pk)²−4pk².

**Trivial twist.** With three double roots, (q/k+p)²=4p at three distinct k. Two of the three values coincide, giving q=0, p=4. Otherwise every simple root must be paired with a root from a different quadratic. Two quadratics cannot share two places, so all three simple-root pairs are the edges of a triangle. The three required points (ab/(a+b),a+b), (bc/(b+c),b+c), (ac/(a+c),a+c) are collinear only if ab+bc+ac=0. Indeed their determinant is, up to sign, (a−b)(a−c)(b−c)(ab+ac+bc)/((a+b)(b+c)(a+c)). The line then has R=d+a+b+c and its cubic product is a square.

This harmonic section never gives an integral mark on a distinct primitive positive coefficient triple with positive integer square anchor X=4d. Define signed roots rᵢ by rᵢ+1=X/(2kᵢ). They are integers since (rᵢ)²=1+aᵢX and the right side is an integer square. The reciprocal-label condition gives Σ(rᵢ+1)=0. Up to permutation write rᵢ+1=g wᵢ with w=(u,v,−u−v), u,v positive coprime integers and g a nonzero signed integer. Primitive normalization gives X=|g|J, with J=gcdᵢ wᵢ(gwᵢ−2)>0. Put H=uv(u+v), B=u²+uv+v². Since 4R=X+2 sign(g) J B/H and gcd(H,B)=1, an integral R implies H|2J. An odd prime dividing H divides exactly one wᵢ. If it divided J, the two other, nonzero opposite w residues would both satisfy gw≡2 mod that prime, implying 4≡0. Hence H is a power of two. The pairwise coprime positive numbers u,v,u+v include exactly one even member, so both odd members must equal 1, which forces u=v=1. This gives a repeated coefficient.

**Product twist.** The leading coefficient comparison puts p in the nonsquare class xᵢxⱼ. Thus none of the quadratics has a double root, by the displayed discriminant. Among six simple-root occurrences the prescribed two odd finite places occur once each. The remaining four occurrences form two pair collisions. These have a common central label k. Scale d, the labels and R by k to normalize the center to 1; let u,w be its distinct endpoints. The line through the two required collision points has

    p=(u+1)(w+1),       q=1−uw.

The unused endpoint roots are u²/(u+1)−q/p and w²/(w+1)−q/p. Assign these, respectively, to an ordered pair of distinct branch places among h_u,h_1,h_w. There are six assignments. Clearing their nonzero denominators and eliminating w gives the rational roots in the following table. Roots u=±1 are impossible because u is distinct from 1 and the collision needs u+1≠0.

| assignments of the two endpoint roots | rational u from resultant | exceptional gcd in w at u=−1/2 |
|---|---|---|
| h_u, h_1 | 1,−1 | |
| h_u, h_w | 1,−1 | |
| h_1, h_u | 1,−1 | |
| h_1, h_w | 1,−1,−1/2 | w−1 |
| h_w, h_u | 1,−1 | |
| h_w, h_1 | 1,−1,−1/2 | w−1 |

The remaining w=1 repeats the central label. The exact polynomial pairs and factored resultants are recorded in path-resultants.json and regenerated by path_resultants.py. This eliminates the product twist.

The independent presentation-by-presentation interpolator affine_sections.py recovered only 4d among 1,634 nonconstant candidates on the 86 labelled seed presentations. The argument above applies to arbitrary rational labels under its hypotheses.
