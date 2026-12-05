# Exact eventual differential maxima for every fixed negative rational exponent

Let a,b>1 be coprime odd integers, D=ab, q=2^m, and gcd(b,q−1)=1. Let f(0)=0 and f(x)=x^(−a/b), where 1/b denotes the inverse modulo q−1. Define D_n(Z) by D_n(w+w^(−1))=w^n+w^(−n). Define the monic degree-D polynomial F by

    F(Z)^2 = D_a(Z)^b D_b(Z)^a.

Its generic geometric permutation group is A_D or S_D. The sign can be decided exactly with the Berlekamp discriminant test of ALL-NEGATIVE-POWERS-EXACT.md. Set ε=1 when the geometric group is A_D and the doubling permutation on Z/D has negative sign, equivalently D≡3 or 5 modulo 8. In all other cases set ε=0.

Let L be the splitting degree of the binary endpoint polynomial

    R(w)=(1+w^b)^a(1+w^a)^b + w^D

when that polynomial is squarefree. Otherwise put L=∞. For every sufficiently large eligible q the exact differential uniformity is

* 2D−4 if ε=1 and m is odd;
* 2D+2 if the first case does not apply and the finite integer L divides m;
* 2D otherwise.

The field-size cutoff q≥(2D+1)^(4D) works. In particular every nonintegral fraction covered here has eventual uniformity at least 2ab−4 in **every** eligible binary extension, independent of its parity. The input transformation concerns the actual multiplicative inverse of b in the ground field, so the resulting monomial needs no permutation hypothesis on a.

Together with the earlier reciprocal-integer papers this gives the exact eventual answer for every fixed negative rational with powers of two removed. If b=1 use ALL-NEGATIVE-POWERS-EXACT.md and ENDPOINT-PERIOD.md. If a=1 and b>1, the function is the inverse permutation of x↦x^(−b), which has the same differential uniformity by exchanging input and output differences. Removing powers of two from numerator or denominator composes with a Frobenius automorphism, preserving uniformity. A signed dyadic exponent in the inverse Frobenius orbit has uniformity two in odd degree and four in even degree.

## Normalizing the derivative

For w in GF(q) other than 0,1 put x=1/(1+w^b). This parametrizes all nonendpoint inputs bijectively, and replacing w by w^(−1) exchanges x with x+1. A direct calculation gives

    (f(x)+f(x+1))^b = (1+w^b)^a(1+w^a)^b/w^D = F(w+w^(−1)).

To see F is polynomial, for odd n the Dickson polynomial D_n(Z) has only odd exponents, degree n and linear coefficient one. Hence D_n(Z)=Z S_n(Z)^2 for a polynomial S_n with S_n(0)=1. Squaring the displayed w-expression gives the claimed product of Dickson polynomials, so F=Z^h S_a^b S_b^a with h=(a+b)/2. It is monic, with a zero of order h at 0. Its remaining zeros consist of (a−1)/2 distinct tags of order b and (b−1)/2 tags of order a; these are reciprocal pairs of nonunity roots of w^a=1 or w^b=1. Those two sets are disjoint. The unique point at infinity of F is totally tamely ramified of odd degree D.

## An indecomposability argument from the zero fibre

Over algebraically closed constants, inertia I at zero is transitive on the central h-tag cluster S, and its remaining orbits have sizes a or b. The kernel K of its action on all exterior tags fixes those tags pointwise. The quotient has order dividing ab because the simple zeros of unity there have odd tame indices a or b and their local normal completions lie in the common tame degree-ab extension. Since gcd(h,ab)=1, K is still transitive on S: its equally sized orbits in S have number dividing both h and the index [I:K].

Take a block system of the geometric folded group with block size t>1, so t divides D. Some block meeting S must also meet its complement: otherwise t divides h, which is coprime to D. Because it contains an exterior point fixed by K, this block is K-invariant; transitivity forces it to contain the full S. The larger inertia I preserves S and hence the block containing it, so the sizes of its orbits in the block give t=h+i a+j b for some nonnegative i,j.

Write α=gcd(t,a) and β=gcd(t,b), whence t=αβ. From 2t=(2i+1)a+(2j+1)b obtain β|(2i+1) and α|(2j+1). Dividing by t produces the sum of positive integers

    2 = [(2i+1)/β] [a/α] + [(2j+1)/α] [b/β].

Both summands must equal one. Consequently α=a, β=b, and t=ab. There is no proper nontrivial block system.

The primitive group has a Jordan set S of size 1<h=(a+b)/2<D/2, because a,b>1 are coprime odd integers. Marggraf's strict half-degree theorem yields G=A_D or S_D. The applicable complete statement and definition appear in Praeger–Shalev, “Bounds on finite quasiprimitive permutation groups”, Section 3, Theorem 3.1(ii) and the preceding paragraph, DOI 10.1017/S1446788700002895. The theorem requires transitivity of the pointwise complement stabilizer on S and does not require that stabilizer to act primitively on S.

## Actual lifted roots and constants

Above each tag Z_i the two physical w-sheets are described by U_i=w_i/(w_i+1), so U_i²+U_i=1/Z_i. Because F has a multiple zero at zero, the sum of the reciprocals of the D generic roots of F(Z)=y is zero. The sum of any chosen U_i therefore lies in F₂. In particular all arithmetic and geometric permutations have even total flips on the D ordered pairs.

The full geometric monodromy on the 2D physical sheets is transitive. Its flip kernel W over G cannot be zero. For G=A_D, trivial W would force A_(D−1), the tag stabilizer, to have a nontrivial binary quotient to exchange its two physical lifts. For G=S_D and W=0, transitivity would identify the physical action with the cosets S_D/A_(D−1), in which every element fixing any individual physical sheet has even sign and A_D has two orbits, each meeting every tag in exactly one lift.

At zero the unique physical central point w=1 has index 2h. Its physical inertia orbit therefore consists of both lifts of every tag in S. The exterior physical clusters have odd tame ramification indices a,b; the kernel of their inertia action has index dividing ab and is still transitive on the 2h central sheets. It fixes individual exterior sheets, so in the proposed coset model it would lie in A_D. This contradicts the separate lift orbits just described. Thus W is nonzero in both cases.

The only constant binary vector of even weight at odd degree D is zero. Subtracting a suitable three-cycle translate of any nonzero W-vector gives a weight-two vector, and two-transitivity gives every such vector. Thus W is exactly the full even-parity flip space. There is no additional constant obstruction on the physical sheets.

When G=S_D every arithmetic coset projects onto S_D. When G=A_D, the sign of arithmetic Frobenius is the sign of doubling on Z/D. This follows at tame infinity by coefficientwise squaring of the D-th roots of unity labeling the leading terms. The sign is negative exactly for D≡3 or 5 modulo 8. Full even flips permit all 2D physical sheets to be fixed whenever the tag identity is available. In a negative coset choose a transposition and clear every flip on its D−2 fixed tags (parity can be corrected on a moved tag). An odd tag permutation cannot have more fixed tags. Frobenius twists and Hasse–Weil realize both configurations over every sufficiently large field in the required coset. An alternating geometric group cannot have a branch fibre losing just one distinct tag: its inertia would be a single transposition. Thus every ramified nonendpoint fibre obeys the same applicable bound.

The degree bound follows by writing the full geometric splitting component with one coordinate w_i for each tagged pair, satisfying (1+w_i^b)^a(1+w_i^a)^b=y w_i^D. Selecting generic distinct reciprocal pairs yields a component birational to the splitting field. Each equation has total degree at most 2D+1 and every finite fibre is zero-dimensional, giving degree Δ≤(2D+1)^D. The component and twists have genus ≤(Δ−1)(Δ−2)/2; at most 4D+1 bad base values have at most 2^(D−1)D! geometric places above each. The same Hasse–Weil estimate as in the preceding integer paper proves the cutoff.

## Evaluating the sign from the half-sum

The negative arithmetic coset indicator can be computed without the general Berlekamp discriminant. If h is even it is exactly the condition D≡3 modulo 8. If h is odd it occurs precisely when D≡5 modulo 8 and the grouped critical-tag sums for P_h in EXACT-ODD-AND-EVEN.md all vanish.

Write a+b=s c with s a power of two and c odd. The logarithmic derivative of the w-expression for y is

    w y'/y = (1+w^(a+b))/[(1+w^a)(1+w^b)].

Its critical points away from zero and infinity therefore have w₀∈μ_c other than one, and u=w₀^a parametrizes the same root-of-unity group. The value there is y₀=(1+u)^(a+b). If h is even then s≥4. Near w₀ the expression may be written as (1+w^(−a))^(s c) times the a-th power of 1 + [w^(−a)/(1+w^(−a))][(w^c)^s+1]. Its first nonconstant term has index at least s, and the logarithmic derivative has order exactly s, so e=s with δ=s or else e=s+1 tame. Before folding, the zero at w=1 has order a+b and different a+b+s−2 by the same logarithmic derivative. The fold w↦Z has relative index two and different two at w=1, hence the folded zero has e=h and δ=h+s/2−2. If c>1 the maximal positive upper breaks at zero and at the nonzero wild critical tags are at most (s−2)/h<1 and 2/s<1, by the conductor bound proved in ALL-NEGATIVE-POWERS-EXACT.md. All remaining ramification is tame odd. Thus G=A_D. When c=1 the sum a+b is a power of two at least eight, giving D≡−a²≡7 modulo eight, so the arithmetic cosets have positive sign regardless of which geometric group occurs. For even h we have D≡3 mod4, concluding the first rule.

Now let h be odd; then c=h, and a,b are congruent to the same e∈{1,3} modulo four. For a critical branch write z=w/w₀−1, R=(1+z)^e, and T=1/(u+u^(−1)). The identities w₀^b=u^(−1), D≡1 modulo four, and characteristic two give, modulo z⁴,

    y/y₀ = [R+T(R+1)²]^e/(1+z)
          = 1 + T z² + T z³.

For e=1 the numerator before division is 1+z+Tz² modulo z⁴. For e=3 one has R=1+z+z²+z³, hence R+T(R+1)²=1+z+(1+T)z²+z³; cubing again gives 1+z+Tz². Each nonzero finite critical branch is quadratic with different two and simple-pole sign coefficient y₀T. The tags are precisely the roots of P_h under u modulo inversion, and y₀=T^(−h). The zero-fibre and infinity inertias are odd. Consequently the geometric sign criteria coincide exactly with those proved for the integer −(2h−1). This proves the second rule and gives a fast implementation by up to (h−1)/2 traces in a binary étale algebra.

## Endpoint arithmetic

At output one the two defined endpoints contribute two, and its nonendpoint inputs correspond bijectively to the GF(q)-roots of R. Neither 0 nor 1 is a root. It has degree 2D, so the possible enhancement above 2D occurs exactly at the stated squarefree splitting degree.

In the negative coset m is odd. The endpoint fibre has at most D−2 rational tags before lifting. If 3 does not divide D, then w=ω and ω² have folded tag Z=1 and satisfy the endpoint equation, since 1+ω^i=ω^(−i) for i not divisible by three. This rational tag provides no GF(q)-physical lift. Including the two endpoints leaves at most 2D−4 inputs. If 3 divides D, the actual nonendpoint solutions to f(x)+f(x+1)=1 are stable under x↦1+x and x↦1/x by multiplicativity. These generate a six-element group acting freely on the nonendpoint points in odd m (the only possible order-three fixed points would lie in GF(4)). The endpoint fibre is therefore two modulo six; the only even size above 2D−4 and no greater than 2D−2 would instead be four modulo six. This proves its asserted value in all cases.

`negative-rational-periods.py 65` computes the enclosed small table. It forms F from the Dickson recurrence, computes the exact Berlekamp discriminant by integer resultants and solves its binary rational Artin–Schreier equation, then determines the endpoint splitting period by distinct-degree factorization. A proper-subgroup sign test is unnecessary because the block argument already proves G contains A_D. The construction and numerical periods are invariant under exchanging a,b, but the field eligibility refers specifically to the actual denominator.

The primitive-block identity, the doubled-sheet action and the no-new-constants step were independently reviewed against the earlier W104 rational parametrization. This supplies exact eventual maxima for prescribed negative fractions and leaves the unrestricted A401119 conjecture open.
