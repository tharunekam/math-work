# Mixed coordinates in the compressed cubic Bose family

Worker w34, Erdos 241. This written result concerns the compressed Bose--Chowla family over odd finite fields, as defined in RESEARCH_BOSE_CHOWLA_SIGN_QUOTIENT.md (underlying opposite-product manuscript blob ecd3364c8de53cc81694fd6218d91d298d6df954). It proves an additional correlation estimate for projected logarithms of two response labels, with three arbitrary input-label weights and one arbitrary response-label weight. It does not give a coefficient-one upper bound for arbitrary integer B3 sets.

Let m be any monic irreducible cubic over k=F_q, theta a root in E=F_(q^3), and let T be the ordered configurations in k^6 satisfying

    f+g=2m,    f=product_(i=1)^3 (X-x_i),    g=product_(j=1)^3 (X-y_j).

The implicit constants below are absolute and may be large. For weights u_1,u_2,u_3,v:k->C of modulus at most one, write U(x)=product_i u_i(x_i). Then

    q^(-3) sum_T U(x) v(y_1)
      = product_i (q^(-1) sum u_i) (q^(-1) sum v) + O(q^(-1/16)).       (1)

Moreover for every nontrivial multiplicative character chi of E^times,

    |q^(-3) sum_T U(x) v(y_1) chi(theta-y_2)| <= C q^(-1/16).          (2)

These statements are uniform in the color weights, cubic, and character. In (2) the error for each fixed y_1, before summing that coordinate and normalizing by q^3, is O(q^(2-1/16)). Roots may repeat within a triple. All statements below include the resulting single rather than double completion at a quadratic double root.

## Cubic division and three applications of Cauchy--Schwarz

Fix y_1=b, write r=b-x_1, s=b-x_2 and z=b-x_3. Evaluation at b forces r s z=C=2m(b), which is nonzero. Conversely choose r,s in k^times and put z=C/(rs); g=2m-f then has the required root b. In the coordinate Y=X-b, its remaining quadratic is

    Y^2+(K-r-s-z)Y+(L-rs-rz-sz),
    K=2(3b+[X^2]m),    L=2m'(b).

Its discriminant D(r,s)=(K-r-s-z)^2-4(L-rs-rz-sz) is a Laurent polynomial. For (1) the signed discrepancy from one completion is the quadratic character of D, with value zero at a double root. For (2) the appropriate trace function K_chi(r,s) is the sum of chi(theta-y) over ordered choices of y=y_2 among the distinct roots of the remaining quadratic (zero if it has no rational root). Its absolute value is at most two.

The three input weights become bounded functions of r, s and rs, respectively. For either kernel K_0=quadratic-character(D) or K_chi, let A be its mean on (k^times)^2 against those three weights. Repeated Cauchy--Schwarz gives

    |A|^8 <= E_{u,v,w in k^times} E_{r,s in k^times}
                   product_{e in {0,1}^3} conjugate^(|e|) K(r U_e,s V_e),
    U_e = u^(e1) w^(e3),    V_e = v^(e2) w^(-e3).                      (3)

For example apply the averaging translation (1,v) to remove the r-only factor, then (u,1) to remove both translates of the s-only factor, then (w,w^(-1)) to remove the four remaining factors depending on rs. At each step take the squared absolute value of the average on a coset of the translating subgroup and expand using two independent points in that coset. Commutativity gives the cube in (3). Its full average is real and nonnegative.

## A private odd divisor survives at each cube vertex

Work over the algebraic closure of k. In its Laurent polynomial ring D has an irreducible factor of odd multiplicity. To see this fix generic r, put B=C/r and t=s+B/s. As a polynomial in t the discriminant D is

    t^2+(6r-2K)t+(K-r)^2-4L+4B.

Its discriminant in t is -32 m(b-r)/r, nonzero. The separable quadratic map s->s+B/s has only two finite branch values, plus and minus 2 sqrt(B). Both roots of this t polynomial could be branch values only if both 6r-2K and (K-r)^2-4L+8C/r vanished identically in r. The latter has leading term r^2, including in characteristic three. Therefore some root of D in s has odd (in fact simple) multiplicity over the algebraic closure of k(r). This implies that D has an irreducible Laurent factor P of odd multiplicity. No component of D in the torus can be an orbit curve r=constant, s=constant or rs=constant: at fixed r different from zero its leading s^2 coefficient is one, and the original expression is symmetric in r,s,z=C/(rs). Thus P is invariant under none of the three one-parameter translation tori in (3).

For all but O(q^2) parameter triples (u,v,w), each translate P(r U_e,s V_e) is a private odd factor of D(r U_e,s V_e), coprime to all the other seven discriminants. Here private means that it does not divide those other discriminants. We detail the uniform exceptional count. Choose a distinct pair of vertices and any Laurent irreducible factor P' of the other discriminant prior to translation. After removing monomial shifts from each factor, equality up to Laurent units requires identical exponent supports and proportional coefficients. If a direction occurs in the relative vertex shift, noninvariance of P in that direction gives two monomials of different weights for that direction. Their coefficient ratio forces an equation const*u^a v^b w^d=1 with at least one nonzero exponent. All exponents are bounded in terms of the fixed degree of the cleared discriminant. The equation has O(q^2) solutions even for constants in the algebraic closure, by fixing the other two variables. The number and degrees of factors and all vertex counts are bounded absolutely. This proves the assertion after excluding their union.

For a good triple, every nonempty subproduct of the eight D's is a nonsquare, even modulo constants in the r-variable over the algebraic closure of k(s). Indeed a private odd factor exists, is nonconstant in r and is primitive with respect to k[s]; Gauss' lemma prevents the rational-function field kbar(s) from removing that odd divisor. For the extra algebraic closure, use the elementary square-root test: divide the polynomial by its leading coefficient in r after clearing its monomial square denominators. In odd characteristic a monic polynomial square has its unique monic square root's upper-half coefficients determined successively by division by 2. Hence being a square over a field extension already implies being a square over the original coefficient field. For all but O(1) choices of s in k^times these same nonsquare tests persist in kbar[r]. Leading coefficients must stay nonzero; an odd degree is already decisive. In even degree at least one residual coefficient in the test is nonzero, and after clearing its denominators it is a nonzero polynomial in s of bounded degree. This argument is applied to only 255 subproducts, all of bounded degree uniformly in the field and the cube parameters.

For K_0 the inner average in r in (3) is now O(q^(-1/2)) by the usual quadratic Weil bound. The exceptional s or parameter tuples contribute O(q^(-1)) to the total. Thus the completion discrepancy, for each b even with arbitrary input weights, is O(q^(2-1/16)).

## Finishing the untwisted box estimate

It remains to average the main single-completion count over b, since the relation rsz=C need not itself be equidistributed for fixed b. We include the large-sieve argument. For a character chi of k^times, extend it by zero at zero and set S_{j,b}(chi)=sum_x u_j(x)chi(b-x). Multiplicative orthogonality counts the solutions modulo q-1 on the multiplicative group. The principal term summed in b with weight v differs from (product of the four weight sums)/q by O(q^2), since exclusion of x=b changes each sum by O(1). For each b the total remaining error is at most q max_{chi nontrivial}|S_{1,b}(chi)| by Cauchy--Schwarz and multiplicative Parseval on the second and third sums.

Select a maximizing chi_b for each b. The normalized vectors chi_b(b-x)/sqrt(q) for distinct b have inner products at most 1/sqrt(q) in modulus, by the Jacobi sum for two distinct linear factors with nontrivial characters, including when their product is principal. Their Gram operator norm is at most 1+sqrt(q) by the row-sum bound. Thus sum_b |S_{1,b}(chi_b)|^2 <= q^2(1+sqrt(q)) and the total orthogonality error is O(q^(11/4)). This is smaller than the completed cube error. Equation (1) follows, including |T|=q^3(1+O(q^(-1/16))).

## The extension-field character on the two-root response

For K_chi, expand the product in (3) by choosing one y_e from the two roots at each vertex. For each good triple of parameters and all but O(1) s, the eight square classes in kbar(r)^times modulo squares are independent by the specialization just proved. Their joint square-root cover of the r-line is therefore geometrically connected of degree 2^8. Take its smooth projective normalization X. Its genus is bounded by an absolute constant by tame Riemann--Hurwitz: the only branch points occur among the boundedly many zeros and poles of the eight bounded-degree discriminants. Away from those and zero and infinity, k-points on the cover mean precisely independent ordered choices of rational quadratic roots at all eight vertices. The finitely many removed r-fibers have bounded effect on the complete sum.

On X consider the tensor product of the eight rank-one finite-order character sheaves associated to the maps Q_e=theta-y_e into the restriction-of-scalars torus Res_(E/k) G_m, using chi or its inverse according to the parity of e. Its trace at each rational point away from the finite excluded set is the desired product of factors. Katz's Lang-torsor construction in *An Estimate for Character Sums*, JAMS 2 (1989), pp. 198-199, describes this sheaf and the base change to the split torus: the three coordinate Kummer characters are Frobenius conjugates of chi, all nontrivial since chi is nontrivial. It is tame and of weight zero. Its zeros and pole punctures on X number O(1). Indeed all functions y_e have bounded map degrees: the degree over the r-line is 256, and their quadratic equations have coefficients of bounded rational degree in r. Equivalently on each two-sheet intermediate curve the fibers of y_e over a fixed generic value involve only boundedly many r, and the remaining degree of the joint cover is at most 128.

We verify geometric nontriviality, which is essential even for a character of small order. Let r_0=b-theta. In the parameter exclusion above also discard, for each e with U_e not the identically constant monomial, the finitely many equations U_e=(b-theta^(q^j))/(b-theta) for j=0,1,2. Each costs O(q^2). For a generic s at r=r_0, the eight quadratics have distinct roots and finite coefficients: D(r_0 U_e,s V_e) has a nonzero leading coefficient in s. Exclude the bounded set of s at which some x_2 or x_3 at a vertex belongs to the three conjugates of theta. By g(theta')=-f(theta') for every conjugate theta', a conjugate can occur as a root at this r only at vertices with U_e identically 1, and only theta itself then occurs. The origin vertex is one of these. Its polynomial g(theta) has a simple zero in the local parameter r-r_0 because exactly its x_1 factor equals theta at r_0 and x_1=b-r. The factors theta-b and theta minus the other quadratic root are units, so choosing the quadratic root y_0=theta makes theta-y_0 vanish to order one.

The full connected square-root cover is unramified over this geometric r_0, with all 256 choices of signs present. Select a point where the origin has its theta root and all other vertices with U_e identically 1 have their other root. All non-origin factors and all their Frobenius-conjugate coordinates are then nonzero and finite. The origin has exactly one split-coordinate factor with a simple zero and nontrivial Kummer character. The tensor product consequently has nontrivial local inertia there. This proves geometric nontriviality.

The trace formula, the tame Euler characteristic formula and the weight bound on compactly supported H^1 of a smooth curve now bound its rational-point sum by O(sqrt(q)): geometric nontriviality kills H_c^2, and the genus and number of punctures bound dim H_c^1 absolutely. These are the same general curve results used in Katz's proof; his line-sum headline theorem alone is not being invoked for X. Bounded omitted fibers and specializations do not affect the estimate. Equation (3), with |K_chi|<=2 on the bad fibers, proves (2). Primary character-sheaf source: https://web.math.princeton.edu/~nmk/old/estcharsums.pdf

## Two consequences and their scope

For principal projected logarithm coordinates H(y)=log(theta-y)/M mod 1, M=(q^3-1)/2, every fixed nonzero integer mode on y_2 defines a nontrivial chi on E^times for sufficiently large q. Thus the two response heights (H(y_1),H(y_2)) have Haar law conditionally against arbitrary products of three input weights, in the sense of unnormalized tested averages. Equation (2) removes all modes with nonzero second frequency even with arbitrary bounded v(y_1). When only the first frequency is nonzero, (1) and Katz's ordinary line bound give the required vanishing. One may retain arbitrary bounded v on the first response in (2); the joint limiting measure is then its empirical marked law in the first coordinate times Haar in the second. Continuous test functions follow by trigonometric approximation, and intervals whose boundary has zero limiting mass follow by continuous sandwiching. These assertions are uniform in all bounded input weights for each fixed Fourier polynomial.

In the modular B3 thinning setting let alpha=|U|/q, delta=1-alpha. Let i,j count the deleted labels in the two ordered triples under the uniform configuration law T. Equation (1) and its interchanged form imply P(i=k)=binom(3,k)delta^k alpha^(3-k)+o(1), and E[j 1_{i=k}]=3delta P(i=k)+o(1), with the two mirrored equations for j. This is a finite set of color tests, so alpha may vary. Put A=(8,-3,2,0), B=(-5,1,-1,0). The left side A_i+A_j+j B_i+i B_j, as a 4 by 4 table, is

    [16, 0, 0, -7]; [0, -4, 0, 0]; [0, 0, 0, -1]; [-7, 0, -1, 0].

Hence its value is at most 16 times the indicator i=j=0. Taking expectations gives P(i=j=0)>=alpha(33alpha^3-37alpha^2+15alpha-3)/8+o(1). A modular B3 thinning forbids such a surviving opposite-product collision. The cubic is strictly increasing (its derivative quadratic has negative discriminant) and has one root alpha_0 in (0,1), approximately 0.627867081548143. Thus limsup alpha<=alpha_0. This assertion concerns the modular construction. Application of the joint height estimate to actual integer carries requires a separate real-variable argument.

## Other base-field scalars and indices three and four

All the cube and mixed-character estimates above extend to f(theta)=zeta g(theta) for each fixed zeta in k^times other than 1, still in odd characteristic. The polynomial relation is f-zeta g=(1-zeta)m. With b=y_1, use

    C=(1-zeta)m(b),  K=(1-zeta)(3b+[X^2]m),  L=(1-zeta)m'(b),
    S=r+s+z,   P=rs+rz+sz,   rsz=C.

The remaining monic quadratic of g in Y=X-b has coefficients (S-K)/zeta and (P-L)/zeta. Multiplying its discriminant by the square zeta^2 gives D=(S-K)^2-4zeta(P-L). With B=C/r and t=s+B/s this is

    t^2+2[(1-2zeta)r-K]t+(r-K)^2-4zeta(B-L),

whose discriminant in t equals 16 zeta(1-zeta)m(b-r)/r. Its two roots cannot both be branch values of s+B/s identically in r since that would imply (r-K)^2-4zeta(B-L)+4B=0, which has a nonvanishing r^2 term. Each fixed coordinate still gives a nonzero quadratic leading term in the free parameter. At any conjugate theta' one now has g(theta')=f(theta')/zeta, preserving simple zeros and all private-sheet arguments. The divisor degree and excluded sets are bounded independently of zeta. For the untwisted main term the same multiplicative relation rsz=C applies. Equations (1)-(2) therefore hold for this relation, with uniform constants.

For a multiplicative subgroup of index in the logarithm denominator described as folding by a subgroup K of order d, the projected period is M=(q^3-1)/d. Whenever K contains such a base-field zeta, any surviving configuration of this relation violates the modular B3 condition, and every fixed nonzero projected height frequency still defines a nontrivial character of the extension field for large q and fixed d. In particular for d=4 take zeta=-1; for d=3, if 3 divides q^3-1 then 3 divides q-1, so K has a nontrivial base-field element. Thus the same conditional height independence holds for both. The half-index full-interval coefficient 2 alpha_0^3 is approximately 0.495031845101443. The corresponding values 3 alpha_0^3 and 4 alpha_0^3 are approximately 0.742547767652165 and 0.990063690202886. To use these values for actual integer B3 sets, as opposed to modular thinnings, one additionally needs the localized physical-carry transfer. The general relation above supplies the character estimates for that separate argument.
