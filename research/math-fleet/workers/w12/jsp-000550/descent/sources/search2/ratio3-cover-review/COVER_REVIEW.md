# Coefficient-three LCM descent and elliptic subgroup at 433

For length five, every disjoint LCM collision satisfying \(F(y)=3F(x)\), with \(F(x)=x(x^2-1)(x^2-4)\), gives a point on one explicit elliptic curve over a degree-15 number field with rational direction \(t=y/x\). The saturation of the three exhibited generators on this curve contains exactly six points of rational direction. Their three slopes produce no admissible integral centers. **The unknown rank of the elliptic curve over the degree-15 field remains an obstruction to closing the coefficient-three case.** The separate rank-four theorem for the genus-two Jacobian is over \(\mathbb Q\).

## The homogeneous squareclass and its pair norm

The displaced center of each interval is its middle integer. An admissible first center is at least three, so \(t\) is finite. The quadratic in \(x^2\) from the product equation has discriminant \(D(t)=9t^6+48t^5-150t^3+48t+81\). With \(T=3t\), the necessary condition is that

\[
H(T)=T^6+16T^5-450T^3+1296T+6561=81D(t)
\]

is a rational square. Let \(L=\mathbb Q(\theta)\) for a root of \(H\), and \(S=\{2,3,5,499\}\). Choose primitive integers \(a,b\) with \(T=a/b\). The norm of \(a-b\theta\) is \(b^6H(T)\), a square. If \(p\notin S\) divides \(b\), the element is a unit at every prime over \(p\). Otherwise it can be divisible only at the single linear root \(\theta\equiv a/b\bmod p\). Separability of \(H\bmod p\) and its unit discriminant justify the simple factor-to-prime correspondence and residue degree one. Norm parity forces even valuations. Thus the homogeneous class lies in the complete global norm-square space unramified away from \(S\), modulo rational scalars. Its dimension seven, certified field-class computation, and ordered quotient generators are established in the sibling `ratio3` packet. They give all 128 candidate classes.

Choose any two roots \(\theta_1,\theta_2\). The monic quadratic polynomial \(Q(T)=(T-\theta_1)(T-\theta_2)\) generates the unordered pair field \(K\) via its coefficients. Full \(S_6\) implies the pair has orbit size 15 and the ordered-pair field \(K'=K(\theta_1)\) is quadratic over \(K\). The homomorphism \(L^\times\to K^\times\) is inclusion at the first root followed by \(N_{K'/K}\). It sends \(T-\theta\) to \(Q(T)\), rational scalars to squares, and commutes with passage to squareclasses. The homogeneous representative has the same pair class since multiplication by \(b\) contributes a square. All 128 candidates have distinct pair images: evaluation at seven split pairs yields character rows 83, 108, 10, 4, 56, 109, 30 with rank seven. At each witness two distinct simple reduced roots define embeddings into \(\mathbb Q_p\), the product character is the residue symbol of the pair norm there, and the basis denominators are units. The square denominators cancel in the character. See `pair_characters.py`.

## Original LCM conditions in all projective residue cells

Write \((x,y)=k(u,v)\) over \(\mathbb Z_p\). Each projective direction appears as \((1,s)\), \(s\in\mathbb Z_p\), or \((s,1)\), \(s\in p\mathbb Z_p\), after absorbing a unit into \(k\). A genuine nonzero common scale satisfies

\[
 (v^5-3u^5)k^4-5(v^3-3u^3)k^2+4(v-3u)=0.
\]

This identity remains necessary when the residue of \(k\) vanishes. The implementation tests the constant term for that residue, which retains its whole congruence class. For an interval centered at \(c\), the valuation of its product divided by its LCM is
\[
D_p(c)=\sum_{p^j\le4}\max(0,\#\{i\in[-2,2]:p^j\mid c+i\}-1).
\]
Higher powers divide at most one of the five consecutive integers. Consequently equal LCM and product ratio three require \(D_p(y)-D_p(x)=v_p(3)\). The checker computes these counts directly, covers both primitive charts, and enumerates every \(k\bmod p^h\).

Up to a rational local scalar the root element in these cells is \(3s-\theta\) or \(3-s\theta\). For a place \(\lambda\mid p\) put \(z\) equal to the element at the cell representative, \(d=3\) or \(-\theta\) its derivative and \(e=v_\lambda(p)\). All points in the cell give the same local squareclass whenever
\[
v_\lambda(z)+2v_\lambda(2)<he+v_\lambda(d).
\]
Indeed the quotient by \(z\) then lies in a square neighborhood of one by Hensel's lemma. In every cell, independently test all rational local scalar classes. A global class passes the cell if one scalar makes the quotients square simultaneously at all stable places. An unstable place contributes no constraint. This is a superset test for realizability; rejection uses a stable incompatibility for every rational scalar.

| Modulus | All projective cells | Cells passing defect and scale | Stable places per passing cell | Classes passing this prime alone | Classes after intersection |
| ---: | ---: | ---: | --- | ---: | ---: |
| 128 | 192 | 28 | Two at each | 6 | 6 |
| 81 | 108 | 12 | Four at eleven, three at one | 8 | 1 |
| 25 | 30 | 28 | Two at 27, one at one | 128 | 1 |

At two the surviving indices are 4, 8, 26, 96, 114, 126. The sole joint index is 8. Direct quotient tests used PARI's local power routine at two and unit residue square testing after exact valuation normalization at odd places. The unresolved constraints above were omitted while preserving the respective cells. The result pertains to prospective LCM collisions; it imposes stronger local conditions than membership of a rational point on the genus-two curve.

## Exact elliptic model and the six signed controls

The independent replay loads the rational-coordinate arrays in `c/next-ratio/algebra.json`. Their field polynomial is irreducible of degree 15, with signature \((3,6)\) and discriminant \(28249432526705625000000000000\). Its exact degree-two and degree-four factors \(Q,V\) multiply to \(H\). Since the coefficients of the two-root factor already generate a field of degree 15 by the orbit calculation, this identifies the given field with \(K\).

The field-square identity for \(9-\theta\) confirms that its root class is index 8, with rational scalar \(-15\). Set \(T_0=9\) and \(\delta=Q(9)\). The pair norm gives \(Q(T)/\delta\) square for every candidate. Since \(Q(T)V(T)=H(T)\) is square, \(V(T)/\delta\) is square also. There are no rational roots of \(H\). Hence every prospective collision lifts to the quartic
\[
 w^2=g(z)=V(9+z)/\delta=az^4+bz^3+cz^2+dz+q^2,\qquad z=T-9 .
\]

The exact elliptic model has coefficients \(a_2=c, a_4=bd-4q^2a, a_6=q^2b^2+ad^2-4q^2ac\), with \(a_1=a_3=0\). For \(z\ne0\) the map has
\[
 X=(2q(w+q)+dz)/z^2,\qquad
 Y=((X^2-4q^2a)z-dX-2q^2b)/(2q).
\]
Its rational inverse is \(z=(2qY+dX+2q^2b)/(X^2-4q^2a)\) on a dense open set, hence the smooth projective models are isomorphic. All projective quartic fibers enter the local enumeration. At \(z=0,w=q\) the point is the elliptic origin. At \(w=-q\) it is the finite point \(A\) with \(X_A=d^2/(4q^2)-c\), \(Y_A=(-dX_A-2q^2b)/(2q)\). The fiber involution sends \(P\) to \(A-P\) because all fibers of the degree-two map are linearly equivalent to \(O+A\). Exact substitution plus elliptic addition verifies both signs for the other two controls. The three generators \(A,G_2,G_3\) map respectively to \(t=3,-7/3,11/9\). A point at infinity would require a square root of \(a\) in \(K\). The exact root calculation gives none, and the local enumeration tests that chart independently.

## Independent 433-adic exhaustion through all depths

The seven simple roots 154, 163, 199, 290, 326, 335, 378 of the field polynomial modulo \(p=433\) supply seven embeddings. Hensel lifting and enumeration of the elliptic curves over \(\mathbb F_p\) give the respective group orders 464, 472, 444, 406, 410, 466, 464, all prime to 433. The quartics and elliptic models have good reduction. All \(a,q\) are units. The common projective target has 33 residues, all finite. The four local branch jets are represented by the Hensel lifts of their simple quartic roots.

At embedding \(i\) define \(\ell_i(B)=\log([N_i]B)/(pN_i)\). The independent checker uses elliptic chords over \(\mathbb Z/p^3\) to reproduce all 21 generator logarithms and all 458 local Taylor rows. For unit \(Y\), it computes successive reduced multiples up to \((d_i-1)B\) where \(d_i\mid N_i\) is the reduction order of \(B\). On the last chord the reciprocal slope equals the formal parameter of \(d_iB\) modulo \(p^3\), by the addition formula and its unit denominators after inversion. At reduction order two it instead uses the reciprocal tangent \(2Y/f'(X)\). As \(a_1=a_3=0\), the formal logarithm agrees with the parameter at this precision. This gives \(\ell_i(B)\) by division by \(p d_i\), with the origin handled separately.

For the invariant differential \(\omega=dX/(2Y)\), the quartic map gives \(dT/\omega=-2w\), so the quadratic Taylor coefficient for \(T\) in the logarithm parameter is \(g'(z)\). At infinity the chart \(1/T\) has linear coefficient \(2w/T^2\) and quadratic coefficient \(b-4aT_0\). Smooth reduction and \(p>3\) justify truncation modulo \(p^3\) on each residue disk; in an integrated invariant differential expansion, degree \(k\ge3\) contributes at valuation at least \(k-v_p(k)\ge3\). All residues and both signs were tested. The infinity chart has no simultaneous point at the seven embeddings.

For a point in the saturation of the three generators, an integer multiple lies in their subgroup. Taking logarithms gives a single rational three-vector \(m\) across all embeddings, with local normalized logarithm \(L_i m\). The first three rows of the generator-log matrix have determinant 259 modulo 433. Thus all three coefficients lie in \(\mathbb Z_{433}\) since every normalized logarithm is integral; this includes denominators originally divisible by 433. It also proves that the three generators are independent.

In a fixed signed residue tuple let \(\mu_i\) be the base logarithm, \(c_i\) the first scaled direction offset, and \(d_i,e_i\) the linear and quadratic Taylor coefficients. The common direction imposes equality of all seven
\[
 c_i+d_i(L_i m-\mu_i)+p e_i(L_i m-\mu_i)^2\pmod{p^2}.
\]
The independent solver subtracts the first equation from each of the other six, enumerates the entire affine solution space for \(m\bmod p\), then solves the six next-digit equations. It tests all 4,104 signed residue tuples, yielding 14 first vectors and six survivors modulo \(p^3\). Their full signed residue data, first and next coefficient vectors match the six exact points \(O,A,G_2,A-G_2,G_3,A-G_3\). Their six row-difference Jacobians have unit maximal minors 68, 365, 375, 58, 21, 412 modulo 433.

For arbitrary depth, compare a survivor with its exact control. The coefficient difference \(v\) is divisible by \(p\). If nonzero, take \(h=\min_j v_p(v_j)\). Every local point difference lies in the formal group with logarithm \(p L_i v\) divisible by \(p^{h+1}\). The leading common-direction difference gives the six homogeneous row-difference equations on \(v/p^h\bmod p\). Terms of degree at least two vanish at this precision and the first derivatives reduce to those of the recorded disk. The unit minor forces all coordinates to vanish, contradicting the definition of \(h\). When \(v=0\) the local points agree by injectivity of the formal logarithm on their common residue disk. A single embedding already detects equality of field points. This proves all-height uniqueness on each signed disk, including torsion translates and all finite-index cosets within the saturation.

| Direction \(t\) | Roots for \(x^2\) in the center equation |
| --- | --- |
| 3 | \(0,1/2\) |
| \(-7/3\) | \(72/137,9/16\) |
| \(11/9\) | \(648/503,81/4\) |

No entry is the square of an admissible integer center. The conclusion concerns the saturation of these three generators.

## Reproduction

Use Python 3.10 or newer and PARI/GP 2.17.2. Preserve the relative layout containing the sibling `search2/ratio3` and `c/next-ratio` inputs. Run from this directory.

    sha256sum -c REVIEW_SHA256SUMS
    python3 pair_characters.py | cmp - pair_characters.json
    python3 lcm_cells.py --gp /path/to/gp | cmp - lcm_cells.json
    python3 chords433.py --gp /path/to/gp | cmp - chords433.json

The global basis can be regenerated with the separate seven-file `ratio3/DESCENT_SHA256SUMS` packet. The three replays above consume its exact arithmetic transcript and the producer's model, jet and intersection receipts. The comparison of every producer jet and surviving tuple follows the independent chord and matrix computations.
