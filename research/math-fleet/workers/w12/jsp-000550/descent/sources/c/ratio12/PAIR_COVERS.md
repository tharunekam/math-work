# The two remaining coefficient-12 pair-field covers

The globally admissible root classes for a possible coefficient-12 LCM collision are 29 and 117. The two genus-one covers over their common degree-15 field have different squareclasses. Class 29 has two known independent points, whose entire saturation gives only the two known slopes. Class 117 has no known point over that field. The finite global Jacobian sieve in MIXED_SIEVE.md has a simultaneous survivor in each class.

## Field and twists

In the original coordinate $T=3t$, let $H$ be the monic sextic defined in fields.gp. Let $K$ be its unordered-pair field, where $H=QV$ with $Q$ monic quadratic and $V$ monic quartic. The field has signature $(3,6)$ and discriminant $19160127952755394953960000000000000000$. If $q_0$ is the corresponding quadratic factor of the reduced sextic and $g_m$ the reduced root-field representative of index $m$, its ordered-pair norm is
$$
 \delta_m=\operatorname{Res}(q_0,g_m).
$$
The two candidate quartics have equations $w^2=V(T)/\delta_m$. A rational multiplier at the root-field level contributes a square under this degree-two norm. The two norms have distinct squareclasses in $K$ by exact field square-root tests. The class-117 norm is also nonsquare, excluding its two projective directions above infinity over $K$.

Of the 21 previously listed rational finite directions on the genus-two curve, only $-34/21$ and $38/27$ realize either selected root-squareclass. Both give mask 29. At the first direction the prescribed twist agrees up to a field square with $Q(-34/7)$, providing a rational origin on this quartic. All 21 prior directions were separately tested for squareness directly on the class-117 quartic, with no roots there.

## The saturation of the two controls on class 29

For the finite elliptic computation set $T'=7T=21t$, absorbing the square scaling into the quartic twist. The base direction is $T'_0=-34$ and the other known direction is $266/9$. Translate $V(T')/\delta$ to $g(z)=az^4+bz^3+cz^2+dz+q^2$ with $z=T'-T'_0$; use the Weierstrass model and mutually inverse formulas from the linked saturation proof. The first generator is the opposite quartic sign at the base point and the second is the first square root at $266/9$ used by PARI. Their opposite points under the quartic involution are respectively the elliptic origin and the difference of the first two generators. The exact algebraic model, both signed ordinates and elliptic coordinates are recorded in algebra29.json. [Elliptic saturation argument and formal expansions](../ratio2-controls/CONTROL_SATURATIONS.md)

At 337 all fifteen embeddings have residue field $\mathbb F_{337}$. The first two embedding logarithms of these generators have determinant 213 modulo 337. Consequently the two are independent, and every point in their saturation has integral $\mathbb Z_{337}$ coordinates in this logarithm basis, regardless of the subgroup index. Test every quartic sign at all embeddings above each common projective direction, including the reciprocal chart. The 13 common directions give 425,984 signed tuples. The first digit equations leave four coefficient vectors and all four survive the second digit. The derivative matrix has full rank at every survivor and the exact signed controls occupy all four. An additional solution in one of these disks would give a nonzero first differing digit in the kernel of that derivative matrix, which is impossible. Thus the saturation has exactly the two stated rational directions, including all torsion translates.

In the original center equation, $x^2$ must be either $882/977$ or $441/169$ at $t=-34/21$, and either $1458/1343$ or $729/121$ at $t=38/27$. None is an integer. A global rank upper bound of two for this elliptic curve, or a separate exclusion of points outside this saturation, remains necessary to settle class 29.

## Bounded anchor search on class 117

As a discovery test, search the degree-15 integral basis for
$$
 T=c+\frac{\sum a_i e_i}{d}.
$$
The five shifts are zero, the two polynomial root averages, and the two known class-29 abscissas in the original $T$-coordinate. The denominators are $1,2,3,4,6,7,9$ and six integral basis elements. Coefficient vectors of support at most three use the nonzero entries $\{-2,-1,1,2\}$, and supports of size four through six use $\{-1,1\}$. Testing pairs of homogeneous numerator and denominator avoids inverting a nonunit in any residue field. Across 48 explicit degree-one residue embeddings the square condition rejects all 30,492,605 presentations. This search is finite and gives no global insolubility result. The two unresolved obligations are a global treatment of the class-29 points outside the known saturation and an arithmetic argument for the anchorless class-117 torsor.

## Replay

From this directory use PARI/GP 2.17.2. The classification uses Python 3 and the bounded discovery search additionally uses NumPy.

    gp -fq -s 512M ../next-ratio/fields.gp root_controls.gp
    gp -fq -s 512M ../next-ratio/fields.gp pair.gp anchors117.gp ellprimes.gp
    gp -fq -s 512M ../next-ratio/fields.gp pair.gp elliptic29.gp prime337.gp jets29.gp > /tmp/r12-jets337.txt
    cmp jets337.txt /tmp/r12-jets337.txt
    python3 ../ratio2-controls/finite_directions.py /tmp/r12-jets337.txt > /tmp/r12-intersection337.json
    cmp intersection337.json /tmp/r12-intersection337.json
    python3 bind29.py /tmp/r12-jets337.txt /tmp/r12-intersection337.json
    gp -fq -s 512M ../next-ratio/fields.gp pair.gp elliptic29.gp export29.gp | sed -n 's/^ALGEBRA //p' > /tmp/r12-algebra29.json
    cmp algebra29.json /tmp/r12-algebra29.json
    gp -fq -s 512M ../next-ratio/fields.gp pair.gp sieve117_factors.gp > /tmp/r12-factors117.txt
    cmp factors117.txt /tmp/r12-factors117.txt
    python3 search117.py
