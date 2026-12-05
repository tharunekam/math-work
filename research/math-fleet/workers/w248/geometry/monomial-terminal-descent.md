# Terminal descent from the multiplicity of monomial projective farthest matrices

Use the registered signed four-generator metric on G=SL₂(Z/n) and the projective quotient Q=G/{±I}, for odd n≥3. Let F_Q be the complete projective terminal sphere. A monomial matrix is diagonal or antidiagonal. Define

* u = number of monomial elements of F_Q;
* e = number of those elements which are diagonal and scalar multiples of I or D=diag(1,−1);
* v = |F_Q|−u.

Write f_G,p_G for the sizes of the signed terminal and penultimate spheres. If the diameters coincide, put m=f_G−2|F_Q|, the number of extra delayed signed translation lifts. Then

    p_G ≥ 8u−2e+2m−2v,
    p_G−f_G ≥ 6u−2e+m−4v.

If the signed diameter exceeds the projective one, p_G≥2f_G independently of the fractions. These comparisons refer to the actual consecutive original signed ranks.

In particular any odd level with at least half of its projective terminal sphere monomial satisfies signed terminal descent. If none of those monomials is a normalizing diagonal (e=0), a fraction of two fifths suffices. If all projective farthest elements are monomial, the common-diameter case gives p_G≥2f_G+2u, and the extension case still gives a factor of two. Every odd principal level with a unique projective farthest matrix satisfies the factor-of-two signed bound. More precisely, in the common-diameter singleton case p_G≥2f_G+2 for a diagonal farthest matrix and p_G≥2f_G+8 for an antidiagonal one.

## Distinct projective predecessor candidates

Represent a diagonal q by diag(a,d), ad=1, and an antidiagonal q by [0,a;c,0], ac=−1. Their displayed nonzero entries are units, also at composite levels. The two right translations of a diagonal have upper-right entry ±a and keep the two diagonal entries. The two left translations have that entry ±d instead. This gives four distinct nonmonomial candidates unless d=±a, in which case it gives two. Distinct diagonal parents cannot share a candidate, since its diagonal entries recover the parent up to the same common sign.

For an antidiagonal parent the right translations keep the top-left entry zero and give lower-right entries ±c. The left translations keep the lower-right entry zero and give top-left entries ±c. All four candidates are distinct, recover their antidiagonal parent from the off-diagonal entries up to sign, and are disjoint from the diagonal-parent candidates. Their lower-left entry is nonzero. Since n is odd and at least three, opposite units are distinct. This accounts for 4u−2e distinct nonmonomial translating candidates.

For each of the e normalizing diagonals also include its right s-neighbor. It is in the preceding sphere. To see this, q conjugates each of s,t,t⁻¹ to another marked letter. It is a nonidentity diagonal and thus is not purely translating. Any geodesic spelling for q contains s, say q=p s v. Then q=(q v q⁻¹) p s spells q at the same length and ends in s. Its s-neighbor is therefore a predecessor. The e candidates so obtained are distinct, antidiagonal, and disjoint from the translating candidates. Exactly v elements in the entire high sphere are nonmonomial, so at most v of the translating candidates can remain high. All other candidates are at the preceding rank by adjacency. None of the listed candidates is pure projectively: a translated diagonal could be pure only if the diagonal parent was the identity; the antidiagonal translates and rotated diagonals have nonzero lower-left entry. The identity and s are not terminal, since s t is outside their unit ball.

## Signed lifts and the extra terminal vertices

A non-pure projective point has two equal-length signed lifts, by flipping the sign of a rotation in a projective geodesic. At common diameter D, every point of F_Q has two terminal lifts (a longer one would exceed D). The other signed terminal points are the distinctive delayed pure lifts −T^k. Their projective translation points t^k are distinct. Indeed any shorter word containing a rotation would lift to both signs at the same distance; a positive delay forces the short lift to be a pure translation of its centered length.

Each extra high −T^k gives two right rotation neighbors over t^k s=[k,−1;1,0], a class with both signed lifts at the same rank. These m projective classes are distinct from the preceding candidates. They differ from diagonal translating candidates by their nonzero lower-left entry and from right antidiagonal translating candidates by the vanishing lower-right entry. A left antidiagonal translating candidate could coincide only with c=±1, making its parent s projectively, which is not terminal. A normalizing diagonal's right s-neighbor could coincide only if its parent were the pure t^k. The new candidates are nonmonomial except when k=0, in which case the candidate is s itself and cannot be terminal. Altogether at least 4u−e+m−v distinct projective candidates are at rank D−1. Each supplies both physical signed lifts. This is the first assertion.

If the signed graph has strictly larger diameter, each farthest signed point is a different delayed lift −T^k. Its two rotating neighbors over t^k s have the common projective distance at most D_Q and also are adjacent at signed distance D_G. Both are exactly one step earlier, and rotating neighbors from different delayed points are distinct. This supplies 2f_G predecessors.

## A unique farthest projective point

Inversion and conjugation by D preserve distance. If F_Q={q}, each fixes q projectively. For odd modulus, D q D=±q forces q to be diagonal or antidiagonal, since 2 is a unit. If diagonal, projective inversion invariance forces d=±a with ad=1, so q normalizes the entire marking. Its three left neighbors are its three right neighbors.

If antidiagonal, q does not conjugate t into {s,t,t⁻¹}: t has order n≥3 and its conjugate is strictly lower unipotent. It normalizes s exactly when a²=±1, by comparing the two diagonal products q s and s q. In that case q s is a normalizing diagonal. If it is nonidentity, the earlier word rotation proves that its s-neighbor q has strictly smaller distance, contradicting the terminal property of q. If it is the identity then q=s, also impossible. Therefore a terminal antidiagonal cannot normalize s. For a singleton, none of the three left neighbors can coincide with any right neighbor, as coincidence would conjugate a marked letter to a marked letter. They give six distinct non-pure predecessors. Besides the four translation candidates already counted, q s and s q are two distinct diagonals; neither can equal a delayed t^k s. This gives 12+2m signed predecessors and the asserted additive eight over 2f_G. In the singleton diagonal case the three projective predecessors instead give 6+2m, an additive two.

This also identifies all three coherent-correction matching sizes for a singleton from the companion arithmetic transport result. They are (1,1,1) in the diagonal case and (0,0,0) in the antidiagonal case. The physical census checks the signed inequalities on every odd level 3,…,101, including fourteen singletons, nineteen entirely monomial projective terminal spheres, and the strictly extending level 89. The remaining nonmonomial-dominated case still requires a general terminal comparison.
