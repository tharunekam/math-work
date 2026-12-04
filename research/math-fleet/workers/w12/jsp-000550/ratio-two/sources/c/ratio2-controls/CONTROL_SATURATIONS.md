# Rational directions on the two known rank subgroups for ratio 2

For the length-five ratio \(2\), the previously known genus-two controls determine three independent points on elliptic twist 4 and five on twist 7 over the degree-15 pair field \(K\). On each twist, the only rational directions in the saturation of its control subgroup are its listed controls. This includes every translate by torsion. The rank upper bounds needed to extend these conclusions to all of \(E_4(K)\) and \(E_7(K)\) remain open here.

| Residual twist | Rational directions \(t\) in the control saturation | Certified rank lower bound | Rank sufficient for full coverage |
| --- | --- | ---: | ---: |
| 4 | \(-2,-1/2,-16/5\) | 3 | 3 |
| 7 | \(2,1/2,-4,8/7,-10/13\) | 5 | 5 |

## The controls and their exact images

The earlier Jacobian certificate counts fourteen finite directions at the reported search height. Its companion transverse-Jacobian certificate preserves all 28 signed point coordinates. I read that list directly. Every point satisfies \(Z^2=9t^6+32t^5-100t^3+32t+36\). The two projective points at infinity have leading ordinates \(\pm3\). No new point-height search entered these results.

| Sextic-field class | All previously recorded directions |
| ---: | --- |
| 0 | \(0,17/18,-27/4,\infty\) |
| 4 | \(-2,-1/2,-16/5\) |
| 7 | \(2,1/2,-4,8/7,-10/13\) |
| 8 | \(-1,41/13\) |
| 12 | \(1\) |

The assignments verify the appropriate algebraic squares in the root field for every direction. Separately, I tested the ordinate directly on **both** pair-field quartics for every control. This second test gave exactly the two sets in the first table. Neither quartic has a \(K\)-rational point over infinity.

Write \(T=9t\). With the chosen finite base direction \(T_0=-18\) for class 4 and \(T_0=18\) for class 7, put \(z=T-T_0\) and
\[
 w^2=g(z)=az^4+bz^3+cz^2+dz+q^2=V(T)/\delta
\]
using the quartic \(V\) and twist representative \(\delta=Q(T_0)\) from the pair-field construction. The model is
\[
 Y^2=X^3+cX^2+(bd-4q^2a)X+(ad^2+b^2q^2-4acq^2).
\]
The forward map off the base fiber is \(X=(2q(w+q)+dz)/z^2\) and \(Y=((X^2-4q^2a)z-dX-2q^2b)/(2q)\). The point \((T_0,q)\) maps to the origin. The opposite point \(B=(T_0,-q)\) maps to \(X_0=d^2/(4q^2)-c,\ Y_0=(-d X_0-2q^2 b)/(2q)\). The two signs at each other control sum to \(B\) under the elliptic law, as checked exactly. For each twist the generator list is \(B\) followed by one elliptic lift for every remaining direction in the table. The other lift is \(B-P\), including at the base fiber. The signed field coordinates and model changes are recorded in `algebra.json`, `elliptic_controls.gp` and the original pair-field source.

## Complete computation inside each saturation

Take the prime \(p=701\). The pair-field defining polynomial has seven simple degree-one roots modulo \(p\), namely \(89,127,221,288,297,302,655\). For these embeddings the models have good reduction, \(a,q\) are units and \(N_i=\#E_i(\mathbb F_p)\) is prime to \(p\). Verify the reduction of the quartic is separable. For the control list define integral normalized logarithms \(\ell_i(P)=\log_{\widehat E_i}([N_i]P)/(pN_i)\). The initial square minors for twist 4 and 7 are \(325\) and \(29\bmod701\). This gives independence over \(\mathbb Q\). For any point in the saturation, the vector of its normalized logarithms belongs to the rational span of the controls. All coordinates in the control basis are in \(\mathbb Z_p\) because this minor is a unit. Thus seven embeddings suffice without computing the global subgroup index.

For each rational projective residue direction test all quartic ordinate residues at every embedding. On a finite disk use the chart \(\phi=T\). For the infinity disk use \(u=\phi=1/T,\ W=u^2 w\), with \(W^2=u^4 g(1/u-T_0)\). In particular the leading coefficient \(a\) must be a square in every residue field for this disk to survive. At 701 it fails this condition for both twists. This includes rational directions whose reduced denominators vanish modulo 701.

On the finite chart the invariant differential of the elliptic model is \(\omega=-dT/(2w)\). Indeed both sides are invariant holomorphic differentials, and near \(z=0,w=q\) the maps have \(X\sim4q^2/z^2\), \(Y\sim8q^3/z^3\), determining the factor. Thus \(D_\omega T=-2w,\ D_\omega^2T/2=g'(z)\). On the infinity chart \(\omega=du/(2W)\), giving \(D_\omega u=2W,\ D_\omega^2u/2=b-4aT_0\) at \(u=0\). The two infinity points there map to \(X=2qW,\ Y=qb+dW\). The verifier uses smooth lifts of the reduced quartic points. A simple branch root lifts to an exact zero-ordinate point by Hensel's lemma and doubles to \(B\), a useful exact log check.

For a chosen base lift \(A_i\), set \(c_i=(\phi(A_i)-r)/p,\ d_i=D_\omega\phi(A_i),\ e_i=D_\omega^2\phi(A_i)/2,\ \mu_i=\ell_i(A_i)\), where \(r\) is the integer chart residue, zero at infinity. Let \(L_i\) be the row of the control logarithms and \(m\in\mathbb Z_p^s\) the coefficient vector. The six-degree calculation's formal Taylor argument applies to this good short model:
\[
(\phi(P_i)-r)/p\equiv c_i+d_i h_i+p e_i h_i^2\pmod{p^2},
\qquad h_i=L_i m-\mu_i .
\]
The formal parameter \(-X/Y\) equals the formal logarithm modulo cubic terms. For inputs at depth \(p\), the cubic error vanishes at the required modulus before division by \(p\).

The program introduces one additional coefficient for the common next digit of \(\phi\), then recursively checks the possible ordinate signs. Inconsistent partial systems prune all their extensions. It enumerates all free residues in consistent systems; the next digit again satisfies linear conditions. The finite character tests and row ranks give the following counts.

| Twist | Common directions | All residue tuples | Coefficients at \(701^2\) | Lifts to \(701^3\) | Row-difference rank in each surviving disk |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 48 | 5,904 | 24 | 6 | 3 |
| 7 | 46 | 5,888 | 20 | 10 | 5 |

The survivors are exactly the signed global controls: the generator \(e_j\) and its opposite ordinate \(e_1-e_j\) for every \(j\). The checker verifies the residue ordinates at each embedding, both digits of each signed integer coefficient vector, and the complete list of admissible projective residue directions. The full-rank difference matrix proves uniqueness throughout every surviving disk. Indeed for another point in the same disk, take the least \(p\)-adic valuation \(h\) of a nonzero coefficient difference. The formal translations start at depth \(h+1\). Dividing the first-order direction differences by \(p^{h+1}\) puts the leading coefficient differences in the kernel of the same matrix modulo \(p\), contradicting the choice of \(h\). Zero coefficient difference gives the same point because the formal logarithm is injective on the kernel of reduction.

I repeated the computation at the completely split prime 4679 using all fifteen embeddings. For twist 4 the 139 common directions give 4,554,752 residue tuples, six coefficient vectors after the first digit and the same six final disks. For twist 7 the 165 common directions give 5,373,984 tuples, 42 coefficient vectors and the same ten final disks. The leading minors are \(1340,3444\bmod4679\), respectively.

## Integral-collision implication and remaining obligation

A collision requires \(1<t<2^{1/5}\). Among the control directions, only \(8/7\) meets this strict bound. Writing \((x,y)=(7h,8h)\) and \(F(z)=z(z^2-1)(z^2-4)\) gives \(F(8h)-2F(7h)=-6h(h^2-1)(141h^2-4)\). The only positive integral scale is \(h=1\), where the five-term intervals overlap.

Accordingly, the unresolved arithmetic is to prove ranks at most 3 and 5 on the two degree-15 models, respectively, or to exhibit additional independent points and check the resulting larger saturations. The current computations establish the stated subgroup results without a class-group assumption, a torsion assumption or a global-rank assertion.

## Reproduction

From the lane directory, use PARI/GP 2.17.2. Let the initial files, in order, be `general/ratio2/classes.gp`, `general/ratio2/pair.gp`, `c/ratio2-controls/known_controls.gp`, `c/ratio2-controls/elliptic_controls.gp`. The following bash commands use that ordered list.

    input=(general/ratio2/classes.gp general/ratio2/pair.gp c/ratio2-controls/known_controls.gp c/ratio2-controls/elliptic_controls.gp)
    gp -q -s 512M "${input[@]}" c/ratio2-controls/jets.gp > /tmp/ratio2-jets701.txt
    cmp /tmp/ratio2-jets701.txt c/ratio2-controls/jets701.txt
    python3 c/ratio2-controls/finite_directions.py /tmp/ratio2-jets701.txt > /tmp/ratio2-cells701.json
    cmp /tmp/ratio2-cells701.json c/ratio2-controls/intersection701.json
    python3 c/ratio2-controls/verify_controls.py /tmp/ratio2-jets701.txt /tmp/ratio2-cells701.json

For the second prime insert `c/ratio2-controls/prime4679.gp` immediately before `jets.gp`. The standalone squareclass-control receipt comes from `general/ratio2/classes.gp`, `known_controls.gp`, and `root_classes.gp` in that order. The source hashes and both prime-specific JSON receipts are in the manifest.
