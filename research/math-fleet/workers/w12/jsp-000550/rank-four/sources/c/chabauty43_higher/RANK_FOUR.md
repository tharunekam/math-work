# Complete exclusion of product ratio \(4/3\) for a length-five LCM collision

There are no positive integer centers \(x,y\) with \(y-x\ge5\) for which the two centered five-term intervals have equal LCM and their products have ratio \(4/3\). This result concerns one of the seven possible ratios for length five. It leaves the other six ratios and the original all-length problem open.

The independently reviewed norm descent shows that such a collision would give a point over \(L\) on one explicit elliptic curve \(E\). Its direction is \(t=y/x=T/27\), with
\[
T=\eta+D/X\in\mathbb Q,\qquad D=\delta c_0,\qquad 1<t<(4/3)^{1/5}.
\]
Here \(\eta,\delta,c_0\), the six-degree number field \(L\), and the equation \(Y^2=f(X)=X^3+a_2X^2+a_4X+a_6\) are fixed as in the norm reduction. The global 2-descent bounds the Mordell–Weil rank by 4. The computation below gives an unconditional rational-coordinate exhaustion for the saturation of four explicitly exhibited independent points. Combining it with that upper bound covers every point of \(E(L)\).

## Four independent points and all finite-index cosets

Use \(P=P_{18}\), \(H=(P_{18}+P_6)/2\), the third point \(R\) found on a small integral model, and the fourth point \(S\) obtained on a 2-covering. The sign of \(H\) and all the coordinates are fixed by the input scripts. All four satisfy the curve equation exactly. Their coefficients in the field power basis are in `algebra43.json`.

At \(p=449\), the defining polynomial of \(L\) splits into six distinct roots. At each resulting embedding, the curve has good reduction, the local denominator factor \(D\) is a unit, and the reduction order \(N_i\) is prime to 449. For any \(A\in E_i(\mathbb Q_p)\), set
\[
L_i(A)=\frac{\log_{\widehat E_i}([N_i]A)}{pN_i}\in\mathbb Z_p.
\]
The formal logarithm on the kernel of reduction is additive, injective and preserves valuations. With formal parameter \(z=-X/Y\), the invariant differential is \(\omega=dX/(2Y)\). It equals \((1+O(z^2))\,dz\) here since \(a_1=a_3=0\), and inversion sends \(z\) to \(-z\). Thus \(\log z=z+O(z^3)\) on \(p\mathbb Z_p\), sufficient to compute \(L_i(A)\bmod p^2\) from the coordinates of \([N_i]A\). For clarity on denominators, the coefficient of a term of degree \(k\) in the logarithm has valuation at least \(-v_p(k)\), by integrating an integral power series. For \(k\ge3\) this yields depth at least \(3v_p(z)\) at this prime.

| Defining root mod 449 | \(N_i\) | \(L_i(P)\) | \(L_i(H)\) | \(L_i(R)\) | \(L_i(S)\) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 67 | 472 | 415 | 112 | 65 | 222 |
| 246 | 476 | 238 | 370 | 130 | 103 |
| 298 | 436 | 409 | 270 | 63 | 412 |
| 354 | 432 | 160 | 406 | 141 | 300 |
| 388 | 488 | 32 | 211 | 276 | 279 |
| 443 | 468 | 157 | 39 | 215 | 266 |

The displayed logarithms are their residues modulo 449. The determinant of the first four rows is \(70\bmod449\); thus the four points are independent. For \(A\) in their saturation there is a common vector \(m\in\mathbb Q^4\) such that \(L_i(A)=L_i\cdot m\) for every \(i\), where \(L_i\) is the row of the four full \(p\)-adic logarithms. Indeed some positive multiple of \(A\) is an integer combination of these points. This includes torsion translations. Integrality of all four left-hand sides and the unit determinant imply \(m\in\mathbb Z_p^4\), irrespective of the global subgroup index. The rank upper bound then implies every \(A\in E(L)\) belongs to this saturation.

## Exhaustive local equations

Take \(\phi_i=T\) on a finite target residue disk and \(\phi_i=1/T=X/(\eta_iX+D_i)\) on the disk at infinity. At the elliptic origin \(T=\eta_i\). These choices cover the full projective line. Enumerate every point of each \(E_i(\mathbb F_p)\), and every six-tuple of points with a common reduced value of \(\phi_i\). No prior assumption about the reduction image of the global subgroup is necessary. For each residue point take a base lift \(B_i\): use the integer \(X\) residue for a point with unit \(Y\), the unique adjacent two-torsion lift when \(Y\) reduces to zero, and the elliptic origin for that origin.

Let \(r\in\{0,\ldots,p-1\}\) be the common reduced chart coordinate, zero on the infinity disk. Put
\[
c_i=(\phi_i(B_i)-r)/p,\quad d_i=(\mathrm d\phi_i/\omega)(B_i),\quad
e_i=\tfrac12(\mathrm d/\omega)^2\phi_i(B_i),\quad \mu_i=L_i(B_i).
\]
For a point in the same disk set \(u_i=L_i\cdot m-\mu_i\). Then the exact formal logarithm of \(A_i-B_i\) is \(p u_i\). The local Taylor formula gives
\[
 (\phi_i(A_i)-r)/p\equiv c_i+d_i u_i+p e_i u_i^2 \pmod{p^2}.
\]
It is sufficient to calculate \(c_i,d_i,\mu_i,L_i\bmod p^2\) and \(e_i\bmod p\). In an integral parameter for the smooth disk the coefficients of \(\phi_i\) are integral. Replacing the parameter by the formal logarithm affects only terms at depth \(p^3\) before division by \(p\). This verifies the Taylor precision also at ramification and at infinity.

On a finite chart away from the elliptic origin the two derivative coefficients are
\[
d_i=-2YD_i/X^2,\qquad e_i=-D_i f'(X)/X^2+4D_iY^2/X^3.
\]
At the origin, \(d_i=0,e_i=D_i\), since \(1/X=z^2+O(z^3)\). In the infinity chart write \(h=\eta_iX+D_i\). Then
\[
d_i=2YD_i/h^2,\qquad e_i=D_i f'(X)/h^2-4\eta_iD_iY^2/h^3 .
\]
These expressions follow by applying \(\mathrm d/\omega\) twice, using \(\mathrm dX/\omega=2Y\) and \(\mathrm dY/\omega=f'(X)\).

For a rational \(T\) all six Taylor values must agree in the common chart. Subtract the first value from the five others. Modulo \(p\) these are five linear equations in \(m\bmod p\). The program uses row reduction and walks every free coordinate over all of \(\mathbb F_p\). For each solution \(a\), write \(m=a+pb\). The equations modulo \(p^2\) are affine linear in \(b\bmod p\), with the same five difference rows \(d_iL_i-d_1L_1\). An inconsistent system discards that \(a\).

| Stage | Complete count |
| --- | ---: |
| Individual points on the six reductions | 2,772 |
| Common projective direction residues | 19 |
| Six-tuples over a common residue | 1,156 |
| Possible \((\text{tuple},m\bmod449)\) at \(449^2\) precision in \(T\) | 806,412 |
| Such pairs admitting a lift to \(449^3\) precision in \(T\) | 4 |

The 806,412 pairs have \(T\)-residue 55, 92, 99, 162, or 322, with counts 2, 806,404, 2, 2, and 2 respectively. Each of the four survivors has a rank-four row-difference matrix. The recorded point reductions and coefficient vectors identify them as precisely the disks of \(\pm P\) and \(\pm P_6=\pm(-P+2H)\). These four points themselves have rational directions and pass the exact model checks.

## Arbitrary-depth uniqueness and the integer lift

Suppose \(A\) has rational direction and reduces to one of these tuples, and let \(C\) be its known matching control. Their coefficient vectors agree modulo \(p\). Write \(a\in p\mathbb Z_p^4\) for the difference. If \(a\ne0\), put \(h=\min_j v_p(a_j)\). The six differences \(A_i-C_i\) lie in the formal groups, with logarithms \(p L_i\cdot a\). Their parameters therefore have depth at least \(h+1\), and after division by \(p^{h+1}\) their leading digits are \(L_i\cdot (a/p^h)\bmod p\). The values \(\phi_i(A_i)-\phi_i(C_i)\) must agree across all embeddings; their first-order terms after the same division are \(d_i L_i\cdot (a/p^h)\bmod p\). The rank-four difference matrix forces \(a/p^h\equiv0\bmod p\), a contradiction. If \(a=0\), zero logarithm and equal reduction force \(A_i=C_i\) in the formal group. Injectivity of a field embedding now gives \(A=C\). This proves completeness to arbitrary depth.

The resulting two directions are \(t=6\) and \(t=18/17\). The former violates \(t<(4/3)^{1/5}\). At \(18/17\) write \((x,y)=(17g,18g)\) with \(g\) a positive integer. For \(F(z)=z(z^2-1)(z^2-4)\) one has
\[
3F(18g)-4F(17g)=-28g(g^2-1)(383g^2-2).
\]
The only positive integral scale is \(g=1\); its centers differ by one, so the two five-term intervals overlap. This proves the stated exclusion.

## Replay

The primary GP run uses PARI/GP 2.17.2. From the lane directory, use the following commands; the Python verifiers use only the standard library.

    gp -q -s 512M general/norm43_field.gp general/norm43_elliptic.gp general/rank43/saturate.gp c/chabauty43_higher/gen3.gp c/chabauty43_higher/gen4.gp c/chabauty43_higher/emit_jets.gp > /tmp/ch43-jets.txt
    cmp /tmp/ch43-jets.txt c/chabauty43_higher/jets_rank4.txt
    gp -q -s 512M general/norm43_field.gp general/norm43_elliptic.gp general/rank43/saturate.gp c/chabauty43_higher/gen3.gp c/chabauty43_higher/gen4.gp c/chabauty43_higher/algebra43.gp | sed -n 's/^ALGEBRA //p' > /tmp/ch43-algebra.json
    cmp /tmp/ch43-algebra.json c/chabauty43_higher/algebra43.json
    python3 c/chabauty43_higher/verify_jets.py c/chabauty43_higher/jets_rank4.txt
    python3 c/chabauty43_higher/intersect_jets.py c/chabauty43_higher/jets_rank4.txt > /tmp/ch43-rank4.json
    cmp /tmp/ch43-rank4.json c/chabauty43_higher/intersection_rank4.json

The independent integer-arithmetic verifier lifts each root of the defining polynomial directly, reconstructs \(E\) from the original norm formulas, and verifies the elliptic equations of all four embedded generators. It computes each formal logarithm by division polynomials modulo \(449^3\), separately enumerates every reduced elliptic point, and reproduces every recorded Taylor coefficient and generator logarithm. On the short equation with translated \(x\)-coordinate and original \(y\), it uses the usual division polynomials \(\psi_n\), \(\Phi_n=x\psi_n^2-\psi_{n-1}\psi_{n+1}\). At \(n=N_i\) the parameter is
\[
z([n]B)=-4y\Phi_n\psi_n/(\psi_{n+2}\psi_{n-1}^2-\psi_{n-2}\psi_{n+1}^2).
\]
For the finite unit-\(Y\) inputs the denominator is verified invertible modulo \(449^3\). The change to short coordinates modifies \(z\) only by \(O(z^3)\), so the claimed precision is preserved. Every two-torsion base point has local logarithm zero.

The historical rank-three intersection can be replayed by omitting `gen4.gp` in the GP command and passing that transcript through the same intersection program. The full-group statement uses the four-generator computation and the separately audited global 2-descent.
