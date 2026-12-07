# Four prescribed square inputs for all polynomial coefficient triples of degree at most three

Fix four distinct positive rational inputs. For any three pairwise distinct rational coefficient polynomials of degrees at most three, at least one nonconstant, there are only finitely many integer parameters producing distinct positive integral coefficients and square products at all four inputs. For each fixed instance these parameters are effectively computable. Combined with FourInputsWithLinearCoefficient.md, this leaves maximal degree at least four and minimal degree at least two as necessary conditions for an infinite polynomial family.

The previous two-pole and equal-degree analysis excludes a constant coefficient and ties for maximal degree. The affine-coefficient theorem already covers any profile containing an affine nonconstant map. Thus it remains to exclude (3,2,2), in which all three coefficients may grow in the same direction on the parameter line. The proof below uses only parity of four fibers, real signs and one polynomial identity.

## Odd roots of the four fibers

Let F,G,H be the maximal cubic and the two quadratics, and S the four levels −1/h. Assume infinitely many valid specializations. On the normalized connected multiquadratic cover there are exactly two poles over infinity, and the equality case of the four-level ramification bound applies. Each radicand has odd degree seven, so infinity ramifies with inertia of order two. The genus-zero cover has degree four, hence two finite branch points B₁,B₂ by Riemann–Hurwitz. Each radicand has an odd number of odd finite roots, all in this two-point set. It has exactly one such root. There are therefore four odd finite incidences across the levels, counted separately for each level.

The cubic has two distinct finite critical points with two distinct critical values in S and only local degree two at these points. Both critical points are real: complex conjugates would have the same real critical value. They are rational because each is the unique ramified point above its rational value. A change of affine coordinate on the parameter line and an independent simultaneous affine change of all values and all levels reduce the cubic to F(t)=4t³−3t. Rational changes are possible by mapping the two critical points to ±1/2 and their two values to ∓1 (with consistent orientation). Only the transformed fiber equalities are used. The leading coefficients of the two transformed quadratics have the same sign. Indeed on the original positive tail both quadratic coefficients have positive leading term, and the changes multiply the two leading terms by the same nonzero factor.

The cubic has eight odd preimages over the four levels. Each quadratic has at least six. Prior maximal-degree equality yields three simple intersections of F with G and three with H, all at the prescribed levels, disjoint and unramified. No further pair involving F can occur. The lower maps can pair at most twice because their difference has degree at most two. Thus the residual count is at least 8+6+6−2(3+3+2)=4. Since it equals four, equality holds throughout. Both quadratics have a critical value in S. Their two intersections are distinct, regular and simple and occur in the four fibers. Their leading coefficients are distinct. After pairing, the cubic has two odd preimages left, and each quadratic has one. The cubic's two points are distinct and exhaust B₁,B₂; denote the quadratic leftovers by b_G,b_H in this same set. Each leftover point has a value distinct from either other map's value at that point.

## Differential identities

Let P(v)=∏_{s∈S}(v−s). By the preceding multiplicities, for nonzero constants c_F,c_G,c_H one has

    P(F)=c_F(t−B₁)(t−B₂) F′²(F−G)(F−H),
    P(G)=c_G(t−b_G) G′²(G−F)(G−H),
    P(H)=c_H(t−b_H) H′²(H−F)(H−G).

These hold by exact divisors and degree. At each of the three intersections F=G, differentiate the first two identities and cancel the nonzero derivatives, common factors and P′ at the shared level. Writing b′ for the other member of {B₁,B₂} relative to b_G gives

    (t−b′)F′ + (c_G/c_F)G′ = 3(F−G).

Indeed the left vanishes on the three simple roots of the cubic difference and its leading term is three times that difference's leading term. Comparing degree two now gives g=4b′ for g the leading coefficient of G. Similarly h=4b″ for the leading coefficient h of H, with b″ the other point relative to b_H. Since g≠h, the small maps leave different branch points, and b_G=h/4, b_H=g/4.

Set r=h/g, so r>0 and r≠1. Comparing the leading coefficients of the three factorizations gives c_F=1/9, c_G=−g²/[16(g−h)], c_H=h²/[16(g−h)]. Put

    k=−9/[16(1−r)],      l=9r²/[16(1−r)].

Thus c_G/c_F=kg and c_H/c_F=lg. Write G=gt²+u t+v and H=rgt²+U t+V. From the two cubic/quadratic differential identities,

    u=−2−2kg²/3,          v=−g/4−u k g/3,
    U=−2−2r l g²/3,       V=−rg/4−U l g/3.

Now differentiate the last two factorizations at the two simple shared roots of G−H and cancel their common nonzero factors. Leading comparison yields the quadratic identity

    kg(t−h/4)G′ + lg(t−g/4)H′ = αg(G−H),
    α=2(k+r l)/(1−r).

Subtract the right side from the left and take the coefficient of t divided by g. It must be zero, but its exact value is

    9(1+r)/8
      + g²[27+90r+18r²+18r³+90r⁴+27r⁵]/[128(1−r)²].

It is strictly positive since r>0. This contradiction completes (3,2,2). The effective enumeration in the last section of FourInputsWithLinearCoefficient.md depends only on finiteness of the fixed polynomial instance and applies verbatim. Run `node verify-two-quadratics.mjs` to reproduce the coefficient identity in Q(r)[g].
