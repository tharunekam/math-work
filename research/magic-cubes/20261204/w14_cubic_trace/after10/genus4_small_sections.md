# Three exponent-one and three exponent-two places

For a noncube rational function D, let C be the smooth model of w³=D(t). Suppose three geometric places on the base have valuation 1 modulo 3 and three have valuation 2 modulo 3. Its genus is four. Consider raw sections U,L in Q(t) with U³−L³=D. They give equivariant rational morphisms C→E₁ on dividing the coordinates by w, where E₁ is the constant smooth Fermat cubic with the difference of the two cubes equal to one. The degree of a nonconstant section is the degree of that morphism. If a degree-three section exists, the raw rational group has rank exactly one. A degree-four section is impossible.

The map on the two quotients by simultaneous cube-root scaling is g=U/L. Both vertical maps in the quotient square have degree three, so deg(g) is the section degree. The residues of valuations of D at the geometric points are exactly the residues of the orders of the three fibers of g over 1,ω,ω², as D=L³(g³−1); poles have valuation zero modulo three. The two last fibers have equal partitions over Q. Three parts are 1 modulo 3 and three are 2 modulo 3. Their combined minimal mass is nine, so the degree is at least three. In degree three all parts exhaust the mass. Since the fiber over either nonreal value has the same partition, the three partitions must each be (2,1). Indeed the possibilities (3) and (1,1,1) in a nonreal fiber cannot yield the required global counts. In degree four the excess over the minimal mass is three. The fiber triple must be (2,2), (2,1,1) and one of (4) or (3,1). These three partitions are distinct, contradicting conjugation. One can also see this by listing the five integer partitions of four and duplicating the partition of a nonreal fiber.

## All cubic maps

The three distinct double points are a rational Galois set labelled by 1,ω,ω². The unique Möbius substitution that sends the point for each label to that label itself is defined over Q. The normalized coprime polynomials P,Q of degree at most three satisfy P(t)−tQ(t)=(t³−1)(ut+v). The three derivative constraints P′(a)−aQ′(a)=0 at a³=1 imply Q(t)≡−3t²(ut+v) modulo t³−1. The cancellation of the quartic term in P then gives, up to a common scalar,
 
    P=2m t³+3t+m,      Q=t³+3m t²+2,      m∈P¹(Q).

For instance Q=d t³−3v t²−3u−d, P=(d+u)t⁴−2v t³+(−4u−d)t−v, so d=−u. The case u=0 is m=infinity. Multiplying the original D by a rational-function cube preserves the entire raw group, and we can use P³−Q³ as D. With q=t³−1 we have D=q²h, where

    h=((2m−1)t+m−2)((4m²+2m+1)t²−2(m²−m+1)t+m²+2m+4).

The binary cubic discriminant of h is −1728(m+1)⁴(m²−m+1)⁴. The resultant of q,h is −729(m−1)(m+1)²(m²−m+1)²(m²+m+1). This includes a possible simple root at infinity. The models at m=±1 have deficient branch support. The identity g_{1/m}(1/t)=1/g_m(t) shows that infinity is equivalent to m=0, with the cube class of D identified up to −1, a rational cube.

## A toric reduction forces a short list

If the rank is at least two, its independent maps give a surjective homomorphism J(C)→E₁². Indeed the rational relations between linearly dependent equivariant maps over Q would have coefficients in End_Q(E₁)⊗Q=Q (equivalently use the differential lines and complex multiplication, as in branch_orbit_rank.md). In characteristic zero the holomorphic forms on C in either of the two nontrivial deck characters have dimension two. For a model w³=q²h with binary cubics q,h they can be written dt/w, t dt/w, qdt/w² and tqdt/w² after choosing infinity unramified. Therefore the complementary abelian surface has its whole holomorphic tangent space in a single Q(ω)-type. Over C its period lattice is a rank-two module over Z[ω], which is free, and the action on tangent space is scalar. The two lattice generators are C-independent because the lattice spans C² over R. Thus this complex torus is isomorphic to E₀², for an elliptic curve E₀ of j=0. The Jacobian is geometrically isogenous to E₀⁴ and has potentially good reduction at every prime. The isogeny over C descends to the algebraic closure since homomorphisms of abelian varieties over algebraically closed fields are unchanged by extension; both isogeny and the j=0 curves' good reduction are realized over finite local extensions.

Write m=a/b in lowest terms, with b positive. At any p≥5 dividing a²+ab+b² the numbers a,b are units and m reduces to a primitive cube root. Over the algebraic residue field q and h separately remain squarefree. They have exactly one common root. Indeed the cross-resultant in the formal indeterminate m has order exactly one at this residue, as m²+m+1 has a simple zero and all other displayed factors are units there. After lifting the three distinct roots of q and of h over the strict local parameter ring, their resultant is the product of the differences, in affine charts or equivalently up to units after moving infinity off the six points. Two common roots would give order at least two. This formal parameter argument works for all p-adic depths of the collision.

On the special marked base, after finite extension the single colliding pair gives a separating edge cutting it from the other four branch points. Both end components support actual branch points of the normalized cubic cover, hence have one connected component above them. The two points in the cluster have exponents 2 and 1. The edge slope is 3 modulo 3, giving three edges above the separating edge. They join the same two connected components and contribute toric rank two to the Jacobian. These assertions are the tame Kummer edge and vertex formulas (Brandt–Helminck, *Tropical superelliptic curves*, Proposition 4.1 parts 2–3, https://arxiv.org/abs/1709.05761). Equivalently, the normalized cover of the annulus between the two components has three components because its local Kummer exponent is divisible by three. The torus rank of a semistable Jacobian is the first Betti number of the dual graph, by the component-normalization sequence for its generalized Jacobian. This contradicts potentially good reduction.

Consequently a²+ab+b² has no prime factor ≥5. It is always odd and, by coprimality, its 3-adic valuation is at most one: when a≡b (mod 3) it is 3a² modulo 9 up to substituting b=a+3k, hence valuation one. Its value is 1 or 3. The identity 4(a²+ab+b²)=(2a+b)²+3b² gives b≤2 and m∈{−2,−1,−1/2,0,1}. Removing degeneracies and inversion leaves m=−2,−1/2,0.

## The three remaining rational parameters

An equivariant map C→E₁ induces a Q-morphism from w³=D/κ to Eκ by writing the same raw coordinates U/w,L/w, for each nonzero rational κ. Independence is unchanged over the algebraic closure by the common cubic twist. Taking κ=2 separates the relevant target from its opposite character. At the good prime 13 the smooth projective curves in the three cases have point counts over the first four finite extensions as follows. A simple branch point, including one at infinity, always contributes a single point on the smooth model. At a finite double root the same rule applies.

| m | point counts over F₁₃ through F₁₃⁴ |
|---|---|
| 0 | 15, 159, 2154, 27987 |
| −2 and −1/2 | 9, 171, 2478, 28899 |

Newton's identities and the Weil functional equation recover the full degree-eight Frobenius polynomial. In each case the factor X²−2X+13 for E₂ divides it exactly once. Two independent rational maps would force its square to divide. The exact polynomial coefficients, counts and polynomial divisions can be replayed in genus4_deg3.gp and genus4_deg3.log. The displayed degree-three section supplies rank at least one in each valid case, completing the assertion. For any other m the same section provides the lower bound, while the toric obstruction provides the upper bound.

Thus a rational signature-(3,3) gap with two independent sections must have every nonzero section of degree at least five. The conclusion concerns the rational function field; rational specializations can have higher rank.
