# A quantified obstruction to sparse Singer puncture compression

**Status: research proof for review, not Lean verified.** The argument below uses the classical Riemann hypothesis for primitive Dirichlet L-functions over a finite rational function field. That analytic input is stated explicitly. The combinatorial implication from the rectangle estimate is elementary. This is a restriction on one proposed construction, not a proof or disproof of Erdos30.erdos_30, and not yet a disproof of the prior uniform repair criterion.

The starting lead is Cinna Davis's unrefereed research note, https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/, section "A deletion bound for all three cyclic constructions." Its Singer argument uses a projective orthogonality map and bounded-frequency character sums. The refinement developed here is that this map is an involution, which rules out its proposed distinct-conjugate-root cases entirely and gives an all-frequency bound. The subsequent piecewise compression argument is new work in this packet; no literature priority claim is made.

## 1. Precise setup and conclusion

Let q be a prime power, n=q+1 and v=q^2+q+1. Start with an affine copy of a classical Singer difference set in Z/vZ. Affine means any unit dilation and translation modulo v. It does not mean an arbitrary hypothetical cyclic planar difference set.

Choose r pairwise nonadjacent cyclic marks to delete and choose an untouched original gap as the outer cut. First rotate the cyclic coordinate so that the retained mark immediately after this cut is 0. Let D denote the resulting normalized representatives in {0,...,v-1}; this normalization is another affine Singer copy. Every reference to the original D below means this set after the outer-cut rotation. The conclusion does not assert an integer-translation relation to representatives taken before that rotation.

Write the retained old marks as 0=a_0<...<a_(k-1), where k=n-r. The two endpoints of the untouched outer gap are retained. Replace each of the r merged interior gaps by a positive integer no larger than its original length; keep all other gaps fixed. Let 0=b_0<...<b_(k-1) be the resulting integer marks and assume that B={b_i} is Sidon over the integers. The offsets s_i=b_i-a_i are nonincreasing and have at most r strict decreases. Thus the retained marks partition into at most r+1 consecutive blocks on each of which s_i is constant.

Put

    R = r+1,
    H = sum(1/j, j=1,...,(v-1)/2),
    E = sqrt(q)*H,
    G = 1 + v*E/n,
    L = (v/n)*((n-r)/R - E) - 1,
    C = 4*sqrt(q)*(1+H)^2.

**Quantified conclusion.** If

    L >= 8*R*G
    n*(L/(4*v))^2 > C + 4*r,

then there is an integer s such that B is a subset of D+s.

Consequently this compression cannot have smaller span than the best k-mark crop of the same affine Singer parent. The two displayed inequalities hold as q tends to infinity whenever

    r = o(q^(1/4)/log(q)).

In particular, for every fixed epsilon>0, the conclusion holds for all sufficiently large q when r <= q^(1/4-epsilon). These are asymptotic statements about this mechanism only. A shrinking-window estimate strong enough to exclude all useful pure crops in this range has not been supplied here.

## 2. The standard analytic input

For a nontrivial primitive even Dirichlet character psi of F_q[T], with conductor Q of degree d, write

    L_psi(z) = sum over monic f of psi(f)*z^(deg f).

Even means trivial on the nonzero constants. The standard theorem is

    L_psi(z) = (1-z)*P_psi(z),
    deg(P_psi) = d-2,
    P_psi(z) = product_j (1-alpha_j*z),  |alpha_j|=sqrt(q).

A precise primary reference restating this theorem is Faifman and Rudnick, "Statistics of the zeros of zeta functions in families of hyperelliptic curves over a finite field," Compositio Mathematica 146 (2010), 81-101, section 2.1, equations (2.1)-(2.4): https://doi.org/10.1112/S0010437X09004308 . Section 2.1 is the general Dirichlet-character statement; the additional assumption that q is odd is introduced only at the start of section 2.2 on quadratic characters. Thus characteristic two is included in the input used here.

The present packet does not formalize or replace this theorem.

## 3. Exact modular blocker parametrization

Work first in canonical Singer coordinates. Let K=F_q, F=F_(q^3), U=ker(Tr_(F/K)), and identify the Singer set with P(U) inside F^*/K^*. An outsider a has a representative delta not in U. A modular equation

    x+y-z = a mod v,  with x,y,z in D,

is equivalent to choosing projective X,Y in U with

    B_delta(X,Y) := Tr(X*Y/delta) = 0.

The class Z=XY/delta is then in P(U) and is uniquely determined. The trace form is nondegenerate, and U has trace annihilator K. If X is in the radical of B_delta restricted to U, then X/delta belongs to K; since delta is outside U, this forces X=0. Hence B_delta is a nondegenerate symmetric bilinear form on the two-dimensional K-space U.

Every projective X has one orthogonal projective Y. There are therefore exactly n=q+1 ordered modular triples. The map M:X->Y is a projective involution: symmetry says that X is the orthogonal of Y as well. In a basis, its matrix can be chosen as J*S, where S is the symmetric matrix of B_delta and J is the standard alternating 2-by-2 matrix. Its square is -det(S) times the identity.

Affine exponent changes merely replace the generating quotient character by another generator and multiply Fourier coefficients by a constant of absolute value one. All estimates below are uniform over these changes and the outsider.

## 4. Why distinct Frobenius-conjugate roots cannot occur

Choose independent u_0,u_1 in U, set X(t)=u_0+u_1*t, and express the orthogonal map by Y(t)=w_0+w_1*t, where w_0,w_1 are also independent over K. Both expressions include the point at infinity through their leading coefficients.

Let xi=-u_0/u_1 and upsilon=-w_0/w_1. Both have degree three over K. In homogeneous coordinates the zero of Y=X composed with M is M^(-1) applied to the zero of X. Thus the map taking xi to upsilon is an involution over K.

Suppose upsilon=xi^(q^j) for j=1 or 2. Since M is defined over K, it commutes with Frobenius. Its third iterate on xi would then equal xi, while its second iterate equals xi. These facts force its first iterate to fix xi, contradicting that xi has degree three and xi^(q^j) differs from xi. A nonidentity projective linear map over K cannot fix a degree-three point either, since its fixed-point equation has degree at most two.

Therefore exactly two possibilities remain:

1. M is the identity, so X and Y represent the same projective point for every parameter.
2. M is nonidentity, and the degree-three minimal polynomials of xi and upsilon are distinct.

There is no distinct-conjugate-root exceptional frequency case.

## 5. All-frequency Fourier bound and every polarity type

Let chi be a generating character of F^*/K^*, of order v, and define

    S(h,k) = sum over P^1(K) of chi(X)^h * chi(Y)^k.

Assume M is nonidentity. If h and k are both nonzero modulo v, form the Dirichlet character modulo the product of the two distinct irreducible cubics by evaluating at xi and upsilon and applying chi^h and chi^k. Each local character is nontrivial, so the conductor is exactly that degree-six product. It is even because chi is trivial on K^*.

After factoring the constant chi(u_1)^h*chi(w_1)^k, the finite-parameter sum is the coefficient of z in its L-polynomial. The point at infinity contributes one in this normalization. Since L(z)=(1-z)P(z), the complete projective sum is the coefficient of z in P. There are four reciprocal roots, all of absolute value sqrt(q). Hence

    |S(h,k)| <= 4*sqrt(q).

If precisely one frequency is zero, use the one remaining irreducible cubic as conductor; the completed polynomial has degree one and gives the stronger bound sqrt(q). The zero-zero coefficient is n. This proves the bound for every nonzero pair in (Z/vZ)^2, not merely fixed or bounded frequencies.

For clarity, the square/nonsquare cases of the bilinear form do not alter that argument:

| Polarity | Projective fixed points | Character treatment |
|---|---:|---|
| q odd, -det(S) a square | 2 | nonidentity, disjoint cubics |
| q odd, -det(S) a nonsquare | 0 | nonidentity, disjoint cubics |
| q even, nonalternating form | 1 | nonidentity, disjoint cubics |
| q even, alternating form | n | identity, diagonal case |

In characteristic two, B_delta(X,X)=Tr(X/sqrt(delta))^2. This vanishes for every X in U exactly when 1/sqrt(delta) is in the trace annihilator K, equivalently delta is in K^*. In canonical coordinates this is the single outsider 0; for the affine set uD+t it is the outsider t. Its ordered triples have x=y. The ordinary one-dimensional Singer character estimate applies there: nontrivial character sums over D have absolute value sqrt(q).

## 6. Uniform rectangle lower bound

Let J be any cyclic interval of residues. Set

    M_a(J) = #{(x,y,z) in D^3 : x+y-z=a mod v, x in J, y in J}.

For normalized Fourier coefficients of an interval indicator, the geometric-series estimate gives

    sum_h |hat(1_J)(h)| <= |J|/v + H <= 1+H.

Indeed, for 1<=h<=(v-1)/2 the unnormalized interval sum has absolute value at most v/(2h), and the opposite frequencies have the same bound. Combining this with section 5 gives, in every nonidentity case,

    M_a(J) >= n*(|J|/v)^2 - C,
    C = 4*sqrt(q)*(1+H)^2.

In the identity case M_a(J)=|D intersect J|. The one-dimensional estimate gives n*|J|/v-E, which is at least n*(|J|/v)^2-C. Thus the same one-sided rectangle lower bound holds for every outsider, including the exceptional diagonal one.

The same one-dimensional calculation gives, for every interval I,

    abs(|D intersect I|-n*|I|/v) <= E.

Every cyclic gap g of D therefore satisfies g<=G: its g-1 interior residues form an empty interval, so n*(g-1)/v<=E.

## 7. Proof of the quantified compression theorem

Choose a largest constant-translation block. It has at least (n-r)/R retained marks. Let its original endpoints be A and B, and write W=B-A for its span. Interval discrepancy gives

    (n-r)/R <= n*(W+1)/v+E,

so W>=L. Recenter the entire compressed set by subtracting this block's offset, calling the new set C_0. The chosen block then coincides with its original retained marks in D intersect [A,B]. At most r members of D intersect [A,B] were deleted.

Every point of C_0 is still in [0,v-1]. To the left of the chosen block, its offset relative to this block is nonnegative, so its new position is at least its old nonnegative position; order keeps it below A. To the right, its relative offset is nonpositive, so its new position is at most its old position, at most v-1; order keeps it above B.

Every other maximal constant-translation block has a distinct offset. Its intersection with D contains at most one point, because two such coincidences would repeat a nonzero ordered difference of the original modular Sidon set. The offset difference is nonzero and has absolute value below v, since the old and new sets both lie in the same fundamental interval after recentering.

Suppose C_0 contains any outsider a not in D. On a side where outsiders occur, take the first outsider encountered from the chosen block. Before reaching it there can be at most one old-D point per other translation block, hence at most r such points. Its distance from the block edge is at most R retained gaps. Nonadjacent deletion means an original retained gap skips at most one old mark; its length is at most 2*g_max, and compression only shortens it. Therefore the outsider is at distance at most 2*R*G from that edge. By L>=8*R*G and W>=L, this distance is at most W/4.

Suppose first that a=B+delta with 0<delta<=W/4. Let J be the last floor(W/4)+1 integers of [A,B]. For any x,y in J,

    A <= B-3*W/4 <= x+y-a <= B-delta < B.

Thus every modular triple counted by M_a(J) has its third mark z=x+y-a genuinely inside [A,B]. There is no modular wrap or change of integer lift. Also |J|>=W/4. The rectangle lower bound yields at least

    n*(W/(4*v))^2 - C >= n*(L/(4*v))^2 - C > 4*r

ordered genuine integer blockers, all three old marks lying in D intersect [A,B].

Deleting one old mark can destroy at most four ordered blockers: at most one in each summand role by unique nonzero ordered differences, and at most two in the output role by unique unordered sums. At most r old marks are missing from the chosen block. Hence some blocker survives wholly inside C_0, contradicting Sidonicity after adjoining its already-present outsider a.

If a=A-delta on the left, use the first floor(W/4)+1 integers of [A,B]. Then A<x+y-a<=A+3W/4<=B, and the same argument applies. There can therefore be no outsider. This proves C_0 subset D, equivalently the stated inclusion B subset D+s.

## 8. Asymptotic scope and remaining obstruction

If r=o(q^(1/4)/log q), then R=r+1 has the same relevant upper scale, n-r is asymptotic to q, H=O(log q), E=O(sqrt(q)*log q), and L is asymptotic to v/R. The first quantified inequality follows from R^2*log(q)=o(sqrt(q)). The second follows from q/R^2 dominating sqrt(q)*(log q)^2 and r. Thus the announced asymptotic conclusion follows.

This does not imply that the uniform Singer puncture criterion is false. To deduce failure at such r one would also need to show that every k-mark crop has insufficiently small span. The available flat-Fourier crop estimate becomes decisive only at the larger displacement scale r much greater than sqrt(q)*log q. There is a genuine gap between those two ranges. The finite q=8, r=3 escape certificate also does not conflict with this asymptotic theorem; the explicit sufficient inequalities are far from satisfied there.

## 9. A separate consequence for the proposed uniform repair criterion

Fix real exponents 0<eta<a<1/4 and set r=floor(q^a). Suppose that for every sufficiently large q under consideration, some normalized affine Singer parent admits an admissible puncture with new circumference

    W_new <= (q+1-r)^2 + C_eta*q^(1+eta).

This is a consequence of the prior proposed repair budget. Indeed, if its functional is denoted by rho to avoid conflict with R=r+1 here, then

    W_new = v-2*r*v/n+rho,
    rho <= r^2+C_eta*q^(1+eta)

give

    W_new <= (n-r)^2-q+2*r-2*r/n+C_eta*q^(1+eta)
          <= (n-r)^2+C_eta*q^(1+eta)

for r<=q/2.

The block-rigidity theorem applies for all sufficiently large q. Thus the output set, after one integer translation, consists of k=n-r points of D. Its containing closed arc has span at most k^2+C_eta*q^(1+eta). The complementary cyclic interval has at least

    v-k^2-C_eta*q^(1+eta)-1
      = 2*q*r+2*r-q-r^2-C_eta*q^(1+eta)-1

residue positions and contains at most r marks of D. Since eta<a and r is asymptotic to q^a, its length is at least (2-o(1))*q*r, and its mean Singer count is at least (2-o(1))*r. The actual count is at most r.

Therefore the proposed uniform budget entails polynomially growing windows with at most roughly half their mean count, for every large q. Random-window heuristics suggest that such a requirement is very strong. No absence theorem for these windows is proved here; fixed-window moment statements do not suffice when r grows as a power of q. This consequence is a diagnostic of the criterion, not a disproof of it.

No all-N lower bound, no root theorem, no Lean receipt, and no new number-theoretic input replacing the explicitly cited classical theorem are asserted by this packet.
