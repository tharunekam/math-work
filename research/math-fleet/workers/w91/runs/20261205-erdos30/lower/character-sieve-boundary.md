# Boundary inertia and exceptional traces on the Bose quartic

The character sieve leaves 3,232 prime powers \(q\ge5\) requiring separate witnesses. The largest is the prime \(315{,}589\). This is an ordinary finite-field argument. The analytic inputs and baseline uniform cutoff appear in [the character sieve](character-sieve.md). The accompanying second replay checks all 4,438 residual rows from that cutoff.

## The contribution of boundary points

Use \(U\subset C\), \(r=5\), \(b=\#(C\setminus U)(\mathbb F_q)\), \(g_*\), and the character sums \(S_\chi\) from the baseline. For a nontrivial character of squarefree order \(d\mid q^2-1\), the geometrically connected degree-\(d\) Lang cover has geometric equation \(z^d=x y^q\). The inertia acting on the character is trivial at a place \(v\) exactly when \(d\mid\operatorname{ord}_v(x y^q)\). Indeed this character is faithful on the deck quotient and a Kummer cover of degree prime to the residue characteristic has ramification index \(d/\gcd(d,\operatorname{ord}_v(x y^q))\) over algebraically closed constants.

At the smooth origin the two affine coordinates have simple zeros. At the two directions \(R^2+R+1=0\) at infinity, both coordinates have a simple pole. This includes the two branches at the ordinary characteristic-three node, where \(u=1/y\) is a local parameter since the two tangent directions have finite slope \((R-1)/u=\pm1\). At \(P=[1:0:0]\) the valuations of \((x,y)\) are \((-1,2)\); at \(Q=[0:1:0]\) they are \((2,-1)\). Thus the five orders are
\[
q+1,\quad -(q+1),\quad -(q+1),\quad 2q-1,\quad 2-q.
\]
The last two are congruent after multiplying one by \(q\) modulo \(q^2-1\). Also \(\gcd(2q-1,q^2-1)\mid3\), by subtracting \(4(q^2-1)\) from \((2q-1)(2q+1)\). Both are divisible by three precisely when \(q\equiv2\bmod3\). Consequently the number \(u_d\) of unramified geometric boundary places equals three if \(d\mid q+1\), with two more when \(d=3\mid q+1\). It equals zero in the other cases. [Boundary coordinates and the Lang equation](bose-primitive-quartic.md)

Over the geometric base apply compact-support localization to \(U_d\subset C_d\), taking the \(\chi\)-isotypic summand. The constants \(H^0(C_d)\) have trivial character. Each orbit in the preimage of one geometric puncture contributes one dimension to \(H^0(C_d\setminus U_d)_\chi\) when inertia acts trivially and zero otherwise, by the permutation representation of the cyclic deck group on the inertia cosets. Thus this weight-zero subspace of \(H_c^1(U_d)_\chi\) has dimension \(u_d\). Frobenius permutes the punctures, so its trace on each orbit of nonrational base points vanishes. At one rational base puncture the one-dimensional trace has absolute value one when the inertia character is trivial, because the action comes from a finite permutation. The rational punctures are among the first three in the displayed list, since \(P,Q\) are exchanged. The quotient is a summand in \(H^1(C_d)\), with all Frobenius eigenvalues of complex absolute value \(\sqrt q\). Combining the dimension \(2g+3\) from the tame Euler characteristic with localization gives
\[
|S_\chi|\le(2g+3-u_d)\sqrt q + \mathbf1_{d\mid q+1} b .
\]
This argument uses the compact-support localization sequence, the deck permutation representation, and the Riemann hypothesis for smooth projective curves. [Cohomology of curves](https://stacks.math.columbia.edu/tag/03VJ) · [Weil bound for curves](https://www2.mathematik.hu-berlin.de/~klingleb/cours/Weil.pdf)

For a prefix of prime factors of \(M\) let \(h\) count those dividing \(q+1\). The absolute coefficient mass of nontrivial characters of order dividing \(q+1\), in the baseline normalization, is
\[
\lambda=\delta(2^h-1)+2^h\sum_{\substack{p_i\text{ in the tail}\\p_i\mid q+1}}(1-1/p_i).
\]
The first term sums the allowed nontrivial prefix orders. For every eligible tail prime there are \(2^h\) prefix orders, including one. The total absolute coefficient mass of order three when \(3\mid q+1\) is \(\gamma=\delta\) if three is in the prefix and \(\gamma=2/3\) if three is in the tail. Otherwise set \(\gamma=0\). For any upper bound \(L\) on the number of primitive exceptional places, the resulting lower bound is
\[
N\ge \theta\{\delta(q+1-b)-b\lambda\}
  -\theta\{(2g_*+3)m-3\delta-3\lambda-2\gamma\}\sqrt q-L. \tag{1}
\]
Relative to the baseline, the gain is \(\theta\lambda(3\sqrt q-b)+2\theta\gamma\sqrt q\), which is nonnegative throughout \(q\ge5\).

## Exceptional traces with full degree

Write \(q=p^a\), \(t=x+y\), \(n=xy\). A primitive \(x\) has \(n\) of order \(q-1\), so \(n\notin\{0,1,-1\}\) for \(q\ge5\). The simultaneous equations \(F=G=0\) imply
\[
t\bigl[n(t-5)+t^2-1\bigr]=0.
\]
At \(t=0\), \(F=0\) forces \(n(n+1)=0\). At \(t=2\), \(F=-(n-1)(n-2)\) and \(G=(n-1)(n-8)\), forcing either \(n=1\) or \(n=2=8\) with characteristic two or three. At \(t=5\), the displayed equation forces \(120=0\), reducing to characteristic two, three or five. In characteristic two the eliminant \(t^2(t-2)H(t)\) below reduces to \(t^5(t-1)^2\), and \(t=1\) forces \(n=1\). The other two possibilities at \(t=5\) were covered by \(t=2,0\), respectively.

At all other common zeros \(n=(1-t^2)/(t-5)\). Substitution gives
\[
(t-5)^2F(t,(1-t^2)/(t-5))=-(t-2)H(t),\qquad
H(t)=t^4-2t^3-5t^2-12t+2.
\]
This also verifies the characteristic-two conclusion from the case \(t\ne0,5\), while \(t=5=1\) there was checked directly. For a primitive \(x\), \(x\ne y=x^q\); consequently the transformation \((x,y)\mapsto(t,n)\) is étale at the two ordered pairs above any such \((t,n)\). Where \(t(t-2)(t-5)\ne0\), the local common intersection multiplicity of \(F,G\) in the \((t,n)\)-plane equals the multiplicity of \(t\) in \(H\): replace \(G\) by \(F+G\) and eliminate \(n\) using its unit coefficient \(t(t-5)\). Each of the two ordered pairs has the same multiplicity. At a singular point this intersection multiplicity is the sum of the orders of \(G\) over the branches of the geometrically integral plane curve \(F=0\), hence still bounds the number of places. Therefore the exceptional loss is at most eight in odd characteristic, and zero in characteristic two.

Since \(x\) is primitive in \(\mathbb F_{p^{2a}}\), it generates that field over \(\mathbb F_p\). It is quadratic over \(\mathbb F_p(t)\) since it solves \(X^2-tX+n=0\) with \(n\in\mathbb F_p(t)\). As \(t\in\mathbb F_q\), it follows that \([\mathbb F_p(t):\mathbb F_p]=a\). In particular the exceptional loss is zero for \(a\ge5\). For \(a\le4\) in odd characteristic one can use twice the total multiplicity of roots of \(H\) of exact degree \(a\) over \(\mathbb F_p\), ignoring \(t=0,2,5\). This procedure accounts for repeated factors in small characteristics.

The program removes the three forbidden linear factors from \(H\). For \(j\mid a\), the monic greatest common divisor with \(T^{p^j}-T\) gives precisely the distinct roots in \(\mathbb F_{p^j}\). Repeatedly dividing by this gcd and recomputing its intersection with the quotient counts their multiplicities. For \(a=2,3\) subtract the degree-one count; for \(a=4\) subtract the degree-at-most-two subfield count. This supplies the indicated exact degree-\(a\) bound without selecting an irreducible polynomial for a finite extension.

## Replay

Run the following command after generating the baseline inventory. The input is checked against its original SHA-256. [Python replay](character_sieve_boundary.py)

~~~~sh
python3 -B character_sieve_boundary.py character-residuals.txt --emit boundary-residuals.txt
~~~~

All rows below use exact integer cross-multiplication and strict square comparison in (1). The baseline already covers all prime powers outside the 4,438 input rows.

| Enabled refinements | Primes remaining | Proper prime powers remaining |
|---|---:|---:|
| Exceptional loss eight or zero | 4,349 | 85 |
| Exceptional loss by trace degree | 4,343 | 85 |
| Boundary inertia with original loss sixteen | 3,166 | 77 |
| Boundary inertia with exceptional loss eight or zero | 3,156 | 77 |
| Boundary inertia with loss by trace degree | 3,155 | 77 |

The combined residual inventory has 3,232 entries with SHA-256 `f4d4175a832c542a4222eeae263daf996801beb8711f19d11d6ff91f855dd233`. Its largest prime is \(315{,}589\) and its largest nonprime power is \(214{,}369\). Earlier finite witnesses retain coverage of every remaining entry. [Native replay](character-sieve-boundary-replay.json) · [Combined residual inventory](boundary-residuals.txt)
