# Independent verification of the length-five defect ratio 4/3

For the surviving ratio \(4/3\) elliptic cover, \(E(L)\) has rank
four. Its only points with rational projective direction are
\(\pm P_{18}\) and \(\pm P_6\). This excludes equal LCMs with
product ratio \(4/3\) in disjoint length-five intervals. Six other
defect ratios remain in the length-five problem.

## Exact identification of the model and four points

The 13 field elements in the frozen power-basis file specify five
coefficients and both coordinates of four points \(P,H,R,S\).
The independent number-field script uses the original monic sextic,
checks the original expression for \(\eta\), and extracts
\(\sqrt{-5}\) by the defining rational function. It reconstructs
\(\delta=\operatorname{ab}_2(486,17)\) and the conjugate cubic
\(\bar h\) from those elements. Writing
\(h_0=\bar h(\eta)\), \(h_1=\bar h'(\eta)\) and
\(h_2=\bar h''(\eta)/2\), it checks
\[
 (D,a_2,a_4,a_6)
 =(\delta h_0,\ \delta h_1,\ \delta^2h_0h_2,\ \delta^3h_0^2)
\]
exactly in \(L\). Each supplied point satisfies
\(Y^2=X^3+a_2X^2+a_4X+a_6\). Direct group operations give
\(Q=2H-P\) and, with \(T=\eta+D/X\),
\(T(P)=486/17,\ T(Q)=162\) exactly. Both coordinates of \(R\)
agree with the reported integral-basis vectors, and both coordinates
of \(S\) agree with the point recovered on its covering.

The two-division cubic is irreducible over \(L\). The previously
reviewed degree-18 field \(M\) contains its actual root
\(\tau=D/(u-\eta)\) from the complementary cubic; we rechecked the
root identity. The point Kummer classes are \(X-\tau\).
We measured each of them against every one of the 42 separating
global characters already verified for \(M(S,2)\). At a good
residue-character place above the unramified rational prime \(q\),
the script verifies the valuation is even and takes the quadratic
character of the unit obtained by dividing out \(q^{v}\).
Binary elimination gives the following coordinates in the frozen
global squareclass basis.

| Point | Kummer mask |
|---|---:|
| \(P\) | 575536378881 |
| \(H\) | 1460295566336 |
| \(R\) | 2800318678153 |
| \(S\) | 3272775828481 |

The 16 sums are distinct and reproduce the entire previously certified
2-Selmer group. There is no rational 2-torsion. The Kummer exact
sequence therefore gives rank four and \(\Sha(E/L)[2]=0\). The four
points span \(E(L)/2E(L)\). Finite odd index is possible, and the
argument below covers it as well as all torsion.

## Every local point and its Taylor coefficients

Set \(p=449\). The independent checker obtains the six distinct roots
of the field polynomial by enumeration in \(\mathbb F_p\) and lifts
each uniquely. It constructs the curve from the same field formulas,
checks the good-reduction discriminant and unit \(D\), and enumerates
the entire elliptic reduction in each of the six places. The local
charts include the elliptic origin and the reciprocal target chart
at infinity. It separately verifies the signed reductions of the
global controls.

For a point \(B=(x,y)\) with unit ordinate, take \(d\) equal to the
order of its reduction. Successive additions modulo \(p^3\) use
only unit denominators until \((d-1)B\). For the final chord put
\[
 s=\frac{X((d-1)B)-x}{Y((d-1)B)-y}\in p\mathbb Z_p.
\]
The ordinate difference in this expression is a unit. If \(s\ne0\),
the chord formulas give \(x(dB)=s^{-2}-a_2-x-X((d-1)B)\) and
\(y(dB)=s^{-1}(x-x(dB))-y\), so
\(-x(dB)/y(dB)=s+O(s^3)\). Exact cancellation \(s=0\) gives
\(dB=O\) and the same congruence. The formal parameter
\(z=-X/Y\) satisfies \(\log z=z+O(z^3)\) to this precision because
\(a_1=a_3=0\) and \(p=449\). More explicitly, degree \(k\) loses at
most \(v_p(k)\) on integration, and \(kh-v_p(k)\ge3h\) for \(k\ge3\)
and \(h\ge1\). As \(d\mid N_i=\#E_i(\mathbb F_p)\) and \(p\nmid N_i\),
the digit pair of \(\ell_i(B)=\log([N_i]B)/(pN_i)\) modulo \(p^2\)
equals \(s/(pd)\). Torsion centers have logarithm zero. This
reconstructs all local logarithms by direct chords.

Writing \(U\) for the actual formal logarithm of translation at a
residue-disk base point, the expansion is
\(x=x_B+2y_B U+f'(x_B)U^2+O(U^3)\), where \(Y^2=f(X)\).
This follows from \(dX/\omega=2Y\) and \(dY/\omega=f'(X)\).
To order two in \(p\mathbb Z_p\) it also follows by expanding in the
integral parameter \(z\), since \(z\equiv U\bmod p^3\).
Composition with \(T\) or \(1/T\) gives both Taylor coefficients,
including affine two-torsion disks. At the origin
\(1/X=U^2+O(U^3)\). We independently matched every one of 2,772
Taylor rows, the 24 logarithms modulo \(p^2\) of the four generators,
and all six reduction orders in the producer's transcript.

## Finite elimination through \(p^3\)

For an arbitrary point \(A\in E(L)\), a multiple of \(A\) is an
integer combination of the four generators since they have full
rank. Hence \(A\) has a common rational logarithm-coefficient
vector \(m\) for all six embeddings. The first four rows of the
six-by-four matrix of generator logarithms have determinant
\(70\bmod449\). Their left sides \(\ell_i(A)\) are integral, forcing
\(m\in\mathbb Z_p^4\). This also includes points whose original
multiple was divisible by \(p\).

For a residue tuple, write \(L_i\) for the generator row, \(c_i\) for
the scaled base coordinate, \(d_i,e_i\) for its two Taylor
coefficients, and \(\mu_i\) for the normalized base logarithm. For
an integer lift \(m\) of a first digit vector define
\[
 u_i(m)=L_i m-\mu_i,\qquad
 F_i(m)=c_i+d_i u_i(m)+p e_i u_i(m)^2 .
\]
Agreement of \(F_i\) modulo \(p\) gives a five-by-four affine system
with difference matrix \(B\), whose rows are \(d_iL_i-d_1L_1\).
The independent checker uses Cramer's rule on a maximal nonzero minor,
then requires exact agreement in all remaining equations. It writes
every solution as \(m=m_0+\sum z_j h_j\bmod p\) with a basis for the
kernel of \(B\).

An additional coefficient digit \(n\) lifts a solution precisely
when \(B n=((F_1-F_i)/p)_{i=2}^6\bmod p\). Using the unreduced
integer lifts \(m_0,h_j\) is valid because their discarded multiples
of \(p\) can be absorbed into \(n\). The residual after solving
the pivot rows of this equation is a quadratic polynomial in the
free \(z_j\bmod p\). Indeed the linear coefficients and constant
of \(F_1-F_i\) before its explicit \(p\)-quadratic term are divisible
by \(p\): the base solves the first equations and each \(h_j\)
annihilates their linear matrix. Evaluation at \(0,\pm e_j\) and
\(e_1+e_2\) recovers all polynomial coefficients for up to two free
variables, which covers every consistent tuple in this certificate.
Every free vector is then tested. This independently computes the
third-order obstruction without the producer's per-vector row reduction.

| First-digit solutions per residue tuple | Number of tuples |
|---:|---:|
| 0 | 1,144 |
| 1 | 8 |
| \(449^2=201{,}601\) | 4 |

The 19 common projective reductions give 1,156 residue tuples and
806,412 first-digit candidates. Four candidates survive the next
digit. Their six signed residue points and coefficient vectors match
\(\pm P,\pm Q\). Their difference matrices have explicit nonzero
maximal minors \(144,144,40,40\bmod449\).

## Exact uniqueness and the collision test

If \(A\) is in a surviving tuple, compare it with its known control
\(C\). They have the same reductions and coefficient difference
\(v\in p\mathbb Z_p^4\). If \(v\ne0\), put
\(h=\min_jv_p(v_j)\). The six formal differences have leading
translated parameters at depth \(h+1\) given by
\(L_i(v/p^h)\bmod p\). Both target directions are rational and
finite on these control tuples, so they have the same coordinate
difference in all embeddings. Its leading-order equality gives
\(B(v/p^h)=0\bmod p\), impossible by the verified unit minor.
If \(v=0\), zero formal logarithm and equal reduction imply \(A=C\).
This proves uniqueness on each full residue disk. No odd-index or
torsion coset was discarded.

The two resulting directions \(t=T/27\) are \(18/17\) and \(6\).
The latter exceeds the required upper bound \((4/3)^{1/5}\).
For the former write \((x,y)=(17g,18g)\). Direct expansion yields
\[
 3F(18g)-4F(17g)=-28g(g^2-1)(383g^2-2),\qquad F(z)=z(z^2-1)(z^2-4).
\]
The only positive integral scale \(g=1\) has center difference one.
It cannot give disjoint length-five intervals.

## Replay

Run in this directory with the published relative lane layout.

    python3 points.py --gp /path/to/gp | cmp - points.json
    python3 jets.py | cmp - jets.json

The first computation uses PARI/GP 2.17.2 in number-field mode.
The second uses the Python standard library and the frozen
rank-two chord verifier's addition and model formulas. Both receipts
record hashes of their computational inputs.
