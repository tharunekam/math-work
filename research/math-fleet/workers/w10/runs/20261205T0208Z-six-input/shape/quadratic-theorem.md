# No quadratic abscissa on the one- or two-singleton base

Use the rational labels, regular anchor, and singleton radicals defined in affine-theorem.md. At least one pair mark is prescribed. Distinct positive pair marks known simultaneously on any positive specialization have distinct branch places. For any such one- or two-mark base, there is no polynomial R(d)∈Q[d] of degree exactly two such that the original cubic at R(d) is a square in the base field.

Indeed the Gₖ(d)=k²+(d−k)R(d) are cubics and their product has odd degree nine. Its squareclass must therefore consist of exactly one of the defining linear singleton classes. Only one required branch place h is used below. Each cubic has an odd number of odd-multiplicity roots. At h exactly one cubic has odd multiplicity, since no three distinct labels can vanish at one place. At any other odd root exactly two cubics have odd multiplicity, and a specified pair can share only the place d_ab=ab/(a+b) with evaluation R(d_ab)=a+b. Places of actual pair collisions are distinct from h. In the graph recording these common odd roots the vertex carrying h has even degree, and the other two vertices have odd degree. There are just two possibilities. In the first there is a single edge connecting the two other vertices; in the second the vertex carrying h is the center of a two-edge path.

Normalize that vertex's label to 1 by scaling d, the three labels and R by its reciprocal. Write u,w for the endpoints. They are nonzero and distinct from each other and from 1. By symmetry the chosen branch is either h=1−1/(u+w) or h=u−u²/(1+w). Its value at the central cubic requires R(h)=1/(1−h), so h≠1. All sums used as collision denominators or as denominators of an actually prescribed pair mark are nonzero.

For R(d)=Ad²+Bd+C with a specified root z of Gₖ, the polynomial quotient is

    Gₖ/(d−z)=A d² + B′ d + C′,
    B′=B+A(z−k),     C′=C−Bk+zB′.

If z is its only odd-multiplicity root the quotient must have zero discriminant. This includes the case of a triple root.

For a two-edge path interpolate R at three distinct places. At s=u/(u+1) and t=w/(w+1) the values are u+1,w+1, and the third value is the specified value at h. Both endpoint quotients must have zero discriminant. The first two records in quadratic-resultants.json give the two univariate elimination tests, depending on which branch is used. For the central branch the resultant has no rational root. For an endpoint branch its only rational root u=−1 forbids the required u,1 collision. All factors removed from either bivariate numerator are nonzero by distinctness and these two genuine collisions.

For one edge let s=uw/(u+w), L=u+w. We now have R(s)=L and R(h)=1/(1−h), with s≠h. All three quotients must have zero discriminant. If h=1−1/L, both specified values are L. Hence R=L+A(d−s)(d−h). The two endpoint quotients are L+A(d−u)(d−h) and L+A(d−w)(d−h). Their discriminants force 4L=A(u−h)²=A(w−h)², so h=L/2. This gives L²−2L+2=0, which has no real solution.

In the remaining case use h=u−u²/(1+w), and write the interpolation pencil as its linear interpolant plus A(d−s)(d−h). Subtract the two endpoint discriminants. Their constant terms cancel, leaving A(d₂A+d₁)=0; the factored d₁,d₂ are in the receipt. With A nonzero, simultaneous d₁=d₂=0 would force 2u²−uw−u+w²+w=u²−w²+1=0. Eliminating w gives u²(8u²−4u+5)=0, impossible for admissible rational u. Otherwise set A=−d₁/d₂. The factor u²−w²+1 is then nonzero, since the numerator of A contains it. The endpoint and central discriminants now give the last two bivariate polynomials in the receipt. Their resultant has only rational roots 0 and 1, both excluded.

The script quadratic_resultants.py obtains the exact resultants and independently checks their rational roots by testing numerator and denominator divisors of each factor. The fixed-shape solver quadratic_sections.py gives a separate control for the 86 recorded presentations. This theorem excludes identities of degree exactly two in the original anchor parameter. The two-square base also contains nonpolynomial functions of d and functions involving the square roots themselves.
