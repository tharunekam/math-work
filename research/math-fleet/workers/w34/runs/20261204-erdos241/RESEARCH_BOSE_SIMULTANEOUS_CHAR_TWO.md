# Simultaneous splitting for cubic logarithmic foldings in characteristic two

Worker w34, Erdos 241. This companion supplies the characteristic-two part of the simultaneous covering argument in the odd-characteristic manuscript at Git blob bc0e3a8a86a34d7e90abc0db20291686b4fef465. The construction-specific cardinality consequence uses the separate physical-height and Lebesgue-point transfer. This is a written result about fixed foldings of a cubic Bose--Chowla family. It does not address all integer B3 sets.

Let k=F_q have characteristic two, E=F_(q^3), m=X^3+m_2 X^2+m_1 X+m_0 monic irreducible over k, and theta a root. Let H be any subgroup of E^times of fixed order d; no base-field scalar assumption is imposed. Put M=(q^3-1)/d. Each of the d-1 nonidentity scalars gives a distinct response cubic to a monic input f=(X-r)(X-s)(X-z). Precisely, for k-linear multiplication T_kappa on k[X]_(<3) identified with E by evaluation at theta, let

    P=(X-r)(X-s),   H_kappa=T_kappa(P)=c X^2+b X+e,
    g_kappa=(X-z)H_kappa+(1-c)m.

The polynomial g_kappa is monic and g_kappa(theta)=kappa f(theta). We prove that, outside O_d(q^2) exceptional ordered triples (r,s,s') in k^3 for the paired-row moment, the 2(d-1) splitting fields over kbar(z) obtained using rows (r,s),(r,s') have Galois group product S_3^(2(d-1)). The exclusions are uniform in m, its coefficients, and H.

## The characteristic-two branch polynomial

Write a given cubic as

    X^3+(a_0+c z)X^2+(b_0+b z)X+(e_0+e z),

where the signs are additions in characteristic two. A repeated root occurs exactly at a zero of

    D(z)=(a_0+c z)(b_0+b z)+(e_0+e z).
    
Indeed the derivative is X^2+(b_0+bz). Substitution of its unique geometric root into the cubic gives this last condition. The usual discriminant is D^2. A repeated root is triple precisely when also (a_0+c z)^2=b_0+b z. Generically c b is nonzero, so D has degree two. Generically c!=1 since the identity c=1 on all monic P would imply the top-coefficient functional lc satisfies lc T_kappa=lc as linear functionals on the full vector space, whereas T_(kappa-1) is invertible. The exceptional case kappa=1 has already been omitted.

For fixed generic r,s the cover is the rational map z=X+(1-c)m(X)/H_kappa(X). Numerator and denominator are coprime: at every conjugate theta' of theta, H_kappa(theta') is the corresponding conjugate scalar times P(theta'), which is nonzero. Thus m and H_kappa are coprime, and c!=1. There are two simple finite poles since c and b are nonzero, together with a simple pole at infinity. This yields a separable map of degree three, hence a transitive geometric group. We will find a finite branch with a double and a simple root that is private to this one factor.

## A calculation covering both types of coincident hyperplanes

Let l_1 and l_2 be respectively the coefficient of X and X^2 on polynomials of degree below three. Put h_0=theta+m_2, nonzero. Multiplication by h_0 on a quadratic c X^2+b X+e has coefficients

    l_2 T_(h_0)=b,
    l_1 T_(h_0)=e+c m_1+m_2 b,
    l_0 T_(h_0)=c m_0+m_2 e.

In particular l_1=l_2 T_(h_0). For every nonzero linear functional l, the map u->l T_u from E to its k-dual is injective, since T_u is invertible when u!=0. It is an isomorphism by dimension. Consequently all proportionalities between branch-leading hyperplanes are accounted for by scalar multiples of these formulas.

Fix a nonzero reference tau in E and study the hyperplane l_1 T_tau(P)=0 in the affine plane of monic P, whenever it is a nonempty affine line. On it write

    T_tau(P)=C X^2+C T,    C not identically zero.

The normalization lc(P)=1 gives C=1/(A+B T) for some constants A,B not both zero. Thus T varies and is a valid rational parameter on a dense part of this line. Write v=l_1 T_tau(P) off the line, using C and e as the other original coefficients. In its function field take the valuation along v=0. For purposes of the ordered (r,s) parameters use a generic point on each relevant component of the preimage; replacing a local uniformizer by a positive power does not affect the leading ratios below.

At v=0 the only scalars whose leading coefficient c b in D(z) vanishes identically on this line have one of the following two forms (together with the reference itself if pertinent):

1. Primary type kappa=a tau, a in k^times: its X coefficient vanishes.
2. Secondary type kappa=a tau h_0: its X^2 coefficient vanishes.

Indeed any linear functional vanishing on the normalized affine line vanishes on its underlying two-dimensional vector plane, since that affine line spans the plane. Apply the functional isomorphism above. Other factors consequently have no escaping z-root at a generic point of this line.

For a primary factor c_kappa=a C and b_kappa=a v. At v=0 the coefficient of z in D(z) is a C(1-a C)(T+m_1). This follows from b_0=e_kappa+(1-c_kappa)m_1 and e_kappa=a C T. If it is nonzero generically, exactly one root escapes to infinity, with simple pole in v (or the corresponding valuation after pullback); the other stays finite. The product v times the escaping root has residue

    R_pr(a)=(1/a+C)(T+m_1).

If the linear coefficient vanishes identically on v=0, no root can have pole with a nonzero value for the residue v z: substitute z=Z/v into D and multiply by v to obtain only a nonzero Z^2 term in the residue polynomial. Thus this special primary factor cannot coincide with any target root whose v z limit is nonzero.

For a secondary factor the original leading coefficient is c_kappa=a v and the X coefficient at v=0 is a C(T+m_1). The constant coefficient of H_kappa there is a C(m_2 T+m_0). Now the z coefficient of D at this node equals

    a^2 C^2(T+m_1)^2 + a C (m_2 m_1+m_0).

For example a_0=b_kappa+(1-c_kappa)m_2, so at c_kappa=0 the z coefficient is (b_kappa+m_2)b_kappa+e_kappa. Thus the residue v z of the escaping root is

    R_sec(a)=C(T+m_1)+(m_2 m_1+m_0)/(a(T+m_1)).

It is not identically zero: C=1/(A+B T) and (T+m_1)^2 has degree two in T, whereas A+B T has degree at most one. Also m_2 m_1+m_0=m(m_2)!=0 by irreducibility. Distinct a give distinct R_sec values. Distinct nonzero primary values are distinct by their formula. A primary and a secondary value cannot coincide identically, since coincidence would make (T+m_1)^2 a constant. In particular any specified nonzero residue in this list is private.

## Choosing a node for every desired factor

For a base-field scalar kappa!=1 take tau=kappa and use the primary branch. The line v=0 is the repeated-root line for P; C=kappa is constant and different from 1. The escaping residue is nonzero. At that root the X^2 coefficient of the cubic has a pole, but its X coefficient is bounded, so the additional triple-root test fails.

For each nonscalar kappa use tau=kappa/h_0 and the secondary branch a=1. Then v=lc T_kappa(P), which is nonconstant on the plane of monic P: if it were constant as an affine function there, l_2 T_kappa would be proportional to l_2, forcing kappa to be scalar. This distinction matters; the primary branch alone can degenerate in characteristic two. Here the X^2 coefficient of the cubic stays bounded because c_kappa z=v z is bounded. The X coefficient has a pole since b_kappa tends to C(T+m_1)!=0 generically. The triple-root test again fails.

The parameter line just used does not have a vertical component after ordering the two roots of P, except that a fixed r pencil is possible for a particular line. We justify the required generic-r assertion precisely. A fixed r line of monic quadratics is P(r)=0. In the interpolation basis at theta and its conjugates, each coefficient functional l_2 T_eta and l_1 T_eta is defined over k; so is the hyperplane. If a normalized nodal line is P(r_0)=0 over kbar, the uniqueness of the pencil implies r_0 in k. This exceptional shape can indeed occur for some eta; it must be handled, rather than excluded by the earlier conic argument in odd characteristic. The ordered pullback is then (r-r_0)(s-r_0)=0 up to a nonzero factor. Its horizontal component s=r_0 still dominates the r-line, and T on that component varies as r varies, since P maps dominantly onto the nodal line. More generally the full pullback of a line is symmetric in r,s, has degree at most one in s for each r, and its zero equation is nonconstant in s for generic r unless it were a nonzero constant on all monic P. Thus there is always a component dominating generic r with a nonconstant image along the nodal line. On it all the distinct residue comparisons hold. The form of the line v=0 on the ordered plane, affine in s at fixed r, allows one to let s approach the node while r remains a generic parameter. The factors of the other row (r,s') have fixed finite branch locations as s approaches its node, with generic s' independent.

This is a generic proof over kbar(r,s,s'). For clarity it implies the required uniform finite-field exclusion as follows. For a target factor D_i, its squarefreeness in z follows from the nonzero linear coefficient at the chosen node. Over the rational function field one of its roots is a double-but-not-triple cubic branch and is disjoint from all other D_j. Therefore D_i does not divide the product of the other D_j and the extra triple-root polynomial (a_0+c z)^2-(b_0+bz). At least one coefficient of the Euclidean division remainder in z is a nonzero rational function of r,s,s'. The nonzero numerator stays nonzero outside O_d(q^2) triples by the polynomial zero bound, also excluding zeros of leading coefficients, denominators and the generic conditions above. Every expression and number of factors has bounded degree in terms of d alone. Repeat for each of the finitely many factors and exchange s,s'. This does not assume that all branch sets are pairwise disjoint; each factor only requires one private branch.

## Monodromy, genus and the mixed-height test

At a private branch the rational map has one ramified point with ramification index two and a separate simple point. Over the algebraic closure, inertia on its three sheets is a transposition, even though the ramification is wild. All other factors are unramified at this finite z because their D_j are nonzero. In the compositum the image of inertia onto the target factor's inertia is surjective. A subdirect subgroup of a product of transitive subgroups of S_3 containing such a transposition in each individual factor is the full product S_3^(2(d-1)): transitivity plus the transposition gives S_3 in each projection, and conjugating its singly supported transposition gives its embedded full S_3. Thus the smooth normalized simultaneous ordered-root curve is geometrically connected.

A tame Riemann--Hurwitz estimate cannot be used to count genus of this characteristic-two cover. A degree estimate suffices. For each factor introduce its first root and its second root. Impose the cubic equation for the first and the monic quadratic equation obtained by dividing the cubic by X minus the first root for the second; the third is determined by their sum and the X^2 coefficient. With z as the base variable, the degrees of these equations are bounded by an absolute constant. The generic fiber has dimension zero; the component dominating z corresponds to the geometrically connected splitting field just proved. Bezout bounds the projective degree of its closure in terms of d alone. Its geometric genus is bounded in terms of that degree, for example by generic birational projection to the plane and the plane curve genus bound. The degrees of the finitely many root coordinate functions are likewise bounded by the degree of the curve, from their generic hyperplane fibers. Removing preimages of branch values and zeros or poles of the character arguments thus costs O_d(1) points.

At the geometric value z=theta, for each factor we have g_kappa=(X-theta)Q_kappa. The other monic quadratic Q_kappa varies with P by an affine automorphism: evaluating at theta^q and theta^(q^2) multiplies the corresponding P-values by kappa^q and kappa^(q^2), and those evaluations are an affine coordinate system for monic quadratics. Therefore outside a bounded-degree exceptional locus Q_kappa has two distinct roots, neither equals theta, and neither is another conjugate of theta. This follows also by excluding the repeated-root line and each evaluation line of Q_kappa; each pulls back to a proper affine line. These exclusions can be made for generic paired rows at cost O_d(q^2). In particular all factors are unramified there. The equality g_kappa(theta)=kappa P(theta)(theta-z) has a simple zero. The same considerations apply to every response tuple in the paired row.

To test the two free projected-log heights per response use character modes with third exponent zero. Common exponents on a whole triple, if present, can first be absorbed into the input weights by the exact product identity and the fact that the projected characters are trivial on H. For any nonzero fixed mode vector the full product group allows selection of a geometric point over z=theta with the theta root assigned to a nonzero slot of one selected factor and to a zero slot in every other factor, including the opposite paired row. The conjugate torus coordinates are all units there. Only one local Kummer character is ramified, at a simple zero, so the tensor Lang character sheaf of the restriction-of-scalars torus is geometrically nontrivial. It is tame (its finite order divides q^3-1). The genus, puncture bound, weight-zero property, trace formula, tame Euler characteristic formula and curve Riemann hypothesis give an O_d(sqrt(q)) complete z-sum for each good pair. For the zero mode the same curve point count is q+O_d(sqrt(q)). This uses the standard sheaf construction in Katz, *An Estimate for Character Sums*, JAMS 2 (1989), pp. 198-199: https://web.math.princeton.edu/~nmk/old/estcharsums.pdf

For completeness, in applying the zero-mode paired moment one centers the single-row count by 1. The same private-factor proof with either unpaired subcollection, or the corresponding product curve projected onto that subcollection, gives each single-row complete mean 1+O_d(q^(-1/2)). Thus its centered paired product is O_d(q^(-1/2)). For a nonzero mode only the mixed paired sum is needed. Bounded values on exceptional triples, followed by Cauchy--Schwarz over the s-row test, give convergence with power saving (at least O_d(q^(-1/4)) after one square root) against arbitrary bounded input label weights on r,s,z. This is the same mixed equidistribution input as in the odd-characteristic master manuscript. It describes all d-1 simultaneous split response triples and the two free heights of each. Applying the localized physical-carry argument to this input supplies the construction-specific bound d p^3<=1 at almost every local retained height density p, also along characteristic-two fields. The full set of integer B3 families is not represented by this construction.
