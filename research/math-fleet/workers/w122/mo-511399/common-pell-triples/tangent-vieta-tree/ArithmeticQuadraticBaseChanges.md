# All arithmetic quadratic base changes of the tangent family

Let \(U(v),X(v)\in\mathbb Q[v]\) both have degree two. Suppose
\[
 (1+X(v))(1+(U(v)+1)X(v))(1+U(v)^2X(v))
\]
takes rational-square values at infinitely many integral parameters \(v\). Then \(X\) is affine in \(U\).

The conclusion also holds when the square-producing parameters are rational and \(U(v)\) is integral. For the primitive tangent family with positive integral \(U\equiv3\pmod4\) and positive integral \(X\), the recurring quadratic inputs are consequently
\[
 \boxed{X=\frac{U-3}{4}\quad\text{or}\quad X=U-2.}
\]
The affine arithmetic classification in [AllRationalInputs.md](AllRationalInputs.md) gives this last conclusion.

This completes the arithmetic quadratic base-change problem, including every residual squarefree polynomial of degree zero or two. The proof covers every rational coefficient choice.

## Squarefree degree and arithmetic specialization

Put
\[
 A=1+X,\quad B=1+(U+1)X,\quad C=1+U^2X,\quad
 \phi(U)=U^2-U-1,\quad M=X-U+2.
\]
Assume \(1,U,X\) are linearly independent. If the leading coefficients of \(U,X\) have positive product, the proof below gives
\[
 \deg\operatorname{sf}(ABC)\ge4.
\]
Here the squarefree part retains precisely the irreducible factors occurring with odd multiplicity, with its constant scalar immaterial to its degree. The target has degree twelve, so its squarefree degree is even.

Write \(ABC=W^2\Delta\). Outside the finitely many zeros of \(W\), at an integral parameter, a rational reduced ordinate \(Y/W(v)\) has bounded denominator because its square is \(\Delta(v)\), the value of a fixed rational polynomial. A fixed denominator clears to integral points on a positive-genus curve. Siegel's theorem gives finiteness. If the product of the two leading coefficients is negative, the target is negative outside a bounded interval, which also gives finiteness.

For rational parameters with integral \(U(v)\), clear its coefficients as
\[
 MU(v)=a v^2+bv+c,\qquad a,b,c,M\in\mathbb Z,\quad a\ne0.
\]
Writing \(v=p/q\) in lowest terms and using \(U(v)\in\mathbb Z\) gives \(q\mid a\). Thus the parameter has a fixed denominator bound, and a fixed rescaling reduces to integral parameters.

## Two factor lemmas

A root shared by \(A,B\) has \(U=0\). A root shared by \(A,C\) has \(U=1\) or \(U=-1\). The identities
\[
 U^2B-(U+1)C=\phi(U),\qquad (U+1)M=B-\phi(U)
\]
show that a common factor of \(B,C\) divides both \(\phi(U)\) and the nonzero polynomial \(M\) of degree at most two. A rational root shared by \(B,C\) would give a rational root of \(z^2-z-1\). Every nonconstant common factor is therefore an irreducible quadratic.

First, a scalar-square \(C\) forces affine dependence of \(U,X\). Complete the square in \(X\), writing
\[
 X=k(v^2+\delta),\qquad U=hv^2+jv+m.
\]
For \(\delta=0\), a monic square root of \(C/(h^2k)\) would differ in square from \((vU/h)^2\) by the nonzero constant \(1/(h^2k)\). Factoring this difference forces both polynomial factors to be constant, contrary to their degrees.

For \(\delta\ne0\), leading coefficients force the monic cubic square root to be
\[
 P=\frac{vU}{h}+\frac{\delta}{2}\left(v+\frac jh\right).
\]
The identity
\[
 P^2-\left(\frac Uh\right)^2(v^2+\delta)
 =-\frac{\delta m}{h}\frac Uh
  +\frac{\delta^2}{4}\left(v+\frac jh\right)^2
\]
must be constant. Its quadratic coefficient gives \(m=h\delta/4\), and its linear coefficient then gives \(j=0\). This makes \(X\) affine in \(U\).

Second, suppose \(G\) is the common quadratic of \(B,C\). Center \(U\) and scale the parameter so that
\[
 G=v^2+v+t,\qquad H=v^2-v+t,\qquad
 \phi(U)=a^2GH,\qquad U=av^2+b.
\]
The nonzero linear term of \(G\) follows from the linear independence of \(1,U,X\). The reflected factors are coprime. A shared root would be zero and would force \(b^2-b-1=0\).

All rational factorizations in this normalization have
\[
 a=-\frac5r,\qquad b=\frac{r^2+2r+5}{4r},\qquad
 t=\frac{5-r^2}{20},\qquad r\in\mathbb Q^\times.
\]
Indeed \((2b-1)^2-(2at)^2=5\), and \(r=(2b-1)+2at\) gives these formulas.

Write
\[
 X=U-2+LG,\qquad c=a+L\ne0.
\]
Then
\[
 \frac BG=L(U+1)+a^2H,\qquad
 \frac CG=LU^2+(U-1)a^2H.
\]
If \(C/G\) were a scalar square, its forced monic quadratic square root would be
\[
 v^2-\frac a{2c}v+\frac{b-1}{a}.
\]
The constant equation gives
\[
 L=\frac{5(r-5)(r^2-2r+5)}{4r^2(r^2+5)}.
\]
After substitution, the remaining quadratic coefficient has numerator
\[
 -16r^4(2r^2-2r+5)
\]
after clearing the nonzero denominators. It cannot vanish for a real \(r\ne0\). Thus the odd part of \(C\) cannot consist solely of the common quadratic \(G\).

## Locating the residual roots

Suppose, for a contradiction, that \(\deg\operatorname{sf}(ABC)\le2\).

If \(A\) is irreducible, a common factor with \(B\) or \(C\) would force \(U\) to take one rational value \(0,1,-1\) in the quadratic field \(\mathbb Q[v]/(A)\). Equal degrees would make \(X\) affine in \(U\). Therefore all roots of \(A\) would belong to the residual squarefree polynomial. The two factor lemmas then exclude both possible odd parts of \(C\), namely a constant and the common quadratic.

The same argument applies when both roots of a split \(A\) remain odd in \(ABC\). A double root of \(A\) is fully treated in [QuadraticBaseChanges.md](QuadraticBaseChanges.md), including its arithmetic residuals. In that case coprimality forces one of \(B,C\) to be a scalar square. The scalar-square \(B\) case gives a degree-six \(C\) whose discriminant is
\[
 -2^{22}k^{22}
 (65536k^4+6544k^3-16944k^2-409k+256).
\]
The quartic has no rational root, as checked by the fifty possible values \(\pm2^j\), \(-16\le j\le8\).

It remains to take two distinct rational roots of \(A\). Normalize them to zero and one,
\[
 A=kv(v-1).
\]
Count the endpoints that still occur with odd multiplicity in \(ABC\). Even multiplicities belong to the square factors throughout.

If exactly one endpoint remains odd, cancellation at the other endpoint by \(B\), at \(U=0\), would leave the odd part of \(C\) equal to a constant or the common quadratic. The two lemmas exclude it. Cancellation by \(C\) at \(U=1\) forces the common quadratic to be absent, since \(M\) has a rational root there. Then \(B\) would be a scalar square with positive leading coefficient and value \(-1\) at that endpoint. Only cancellation at \(U=-1\) remains.

If both endpoints are canceled, assigning both to \(B\) gives the same value \(U=0\) at both roots and forces affine dependence. Assigning both to \(C\) forces the distinct values \(U=-1,1\). Here \(B,C\) are coprime, and \(B\) takes values \(1,-1\). The squarefree-degree bound therefore forces \(C/A\) to be a scalar square. Write \(z=v(v-1)\) and
\[
 U=hz+2v-1.
\]
Then
\[
 \frac CA
 =U^2-\frac{h^2z+2h(2v-1)+4}{k}.
\]
A quadratic square root must have the form \(U-d\). The coefficients of \(z\) and \(2v-1\) force \(d=h/(2k)\) and \(d=h/k\), respectively. This is impossible for \(h\ne0\).

The remaining profiles are one canceled endpoint at \(U=-1\), and mixed canceled endpoints at \(U=0\) and \(U=\pm1\).

## One canceled endpoint at \(U=-1\)

### Coprime \(B,C\)

Normalize
\[
 X=kv(v-1)-1,\qquad U=hv^2+jv-1.
\]
The degree parities force \(B\) to be a scalar square. Since \(B(0)=1\), it is a rational polynomial square. Write its square root as \(qv^2+\rho v+1\), and put \(t=q/k\). Coefficient comparison gives
\[
 h=t^2k,\quad
 \rho=-\frac{t^2k}{2(t+1)},\quad
 j=\frac{t^2k}{t+1},
\]
and
\[
 (t+2)\bigl(kt(t+2)+4(t+1)^2\bigr)=0.
\]
The values \(t=0,-1\) are excluded by the nonzero leading coefficients and the preceding coefficient equations. The branch \(t=-2\) gives \(U=4X+3\). The remaining branch is
\[
 k=-\frac{4(t+1)^2}{t(t+2)}.
\]

After clearing the fixed rational-function denominator of \(C\), its discriminant factors as
\[
 -2^{36}t^{10}(t-1)^2(t+1)^{30}(t+2)^{14}(2t+1)^2P_8(t),
\]
where
\[
 P_8(t)=4t^8+44t^7+175t^6+362t^5+476t^4
       +88t^3-868t^2-176t-16.
\]
A rational root of \(P_8\) must be one of the fourteen values \(\pm2^j\), \(-2\le j\le4\). Every value is nonzero. The only remaining rational parameters are \(t=1,-1/2\). At each, the squarefree degree of \(AC\) is six.

The required degree bound would force repeated roots of \(C\), so this discriminant list is exhaustive for the branch.

### A shared quadratic \(G\)

Use the shared-factor parameter \(r\) from the second lemma. A rational endpoint \(z\) with \(U=-1\) satisfies
\[
 20z^2=(r+1)(r+5),\qquad
 L=\frac{20}{10z+3r+5}.
\]
The denominator is nonzero because \(G\) cannot meet an \(A\) endpoint. The discriminant condition for \(B/G\) is exactly
\[
 (-r+10z-15)(-r+10z+1)=0.
\]
The two linear possibilities, substituted into the conic, give
\[
 r^2=50\qquad\text{or}\qquad r^2+8r+6=0.
\]
Both have irrational roots. This closes the one-canceled-endpoint profile.

## Mixed canceled endpoints

Normalize
\[
 U=hv(v-1)+sv,\quad X=kv(v-1)-1,\qquad s\in\{1,-1\}.
\]
For \(s=1\), the rational root of \(M\) at the \(U=1\) endpoint excludes a common quadratic of \(B,C\).

For \(s=-1\), suppose a common quadratic exists. In its parameterization, let the \(A\) roots at \(U=0,-1\) have coordinates \(z,w\). The equations \(LG(z)=1\), \(LG(w)=2\) give
\[
 w=2z+\frac{5-r}{10},\qquad
 20z^2=r^2+2r+5,\qquad 20w^2=r^2+6r+5.
\]
Elimination gives
\[
 10(5-r)z+4r^2+25=0.
\]
The value \(r=5\) is impossible. Substitution for \(z\) then gives
\[
 r^2(11r^2+40r+150)=0,
\]
which has no real solution with \(r\ne0\). Thus \(B,C\) are coprime in both mixed cases.

Set
\[
 B_3=\frac Bv,\qquad C_5=\frac C{v-1}.
\]
They have degrees three and five and must each have squarefree degree one. Their discriminants therefore vanish. Put
\[
 D_B=\frac{\operatorname{disc}_v(B_3)}k,\qquad
 D_C=\frac{\operatorname{disc}_v(C_5)}{h^6k}.
\]
The exact elimination certificates are
\[
 \operatorname{Res}_k(D_B,D_C)=
 \begin{cases}
 -256h^{15}P_{18}(h),&s=1,\\
 -256h^{15}(h+8)^2P_9(h),&s=-1.
 \end{cases}
\]
All integer coefficients are recorded in [quadratic-arithmetic-certificate.json](quadratic-arithmetic-certificate.json).

| Polynomial | Degree | Leading coefficient | Prime | Values at every residue, in order |
|---|---:|---:|---:|---|
| \(P_{18}\) | 18 | 9245 | 3 | \(2,2,1\) |
| \(P_9\) | 9 | 37 | 11 | \(2,6,1,2,3,9,1,6,6,9,10\) |

The leading coefficients are units at the displayed primes. A rational root would therefore have an integral residue at that prime. The table excludes every such root, including rational candidates with denominators.

Only \(s=-1,h=-8\) remains. The specialized gcd gives \(k=-64/27\), and
\[
 B_3=\frac{(8v-5)^3}{27},\qquad
 C_5=-\frac{(8v-3)^2(64v^3-64v^2+19v+3)}{27}.
\]
Their product has squarefree degree four. The final mixed profile is excluded.

## Replay and degree bounds

Run the symbolic verifier with

    python verify-quadratic-arithmetic.py

It reconstructs the factor identities, discriminants, resultant coefficients, and rational-root exclusions. It also executes the preceding double-root verifier.

Run the independent verifier with

    python verify-quadratic-arithmetic-independent.py

It uses standard-library fraction-free integer Sylvester determinants and rational polynomial gcds, reconstructing every discriminant from the raw quadratic \(U,X\).

The independent replay checks the cubic discriminant identities on a \(5\)-by-\(5\) grid, using bidegree at most \((4,4)\). It checks the quintic identities on a \(17\)-by-\(9\) grid, using bidegree at most \((16,8)\). These give 356 exact discriminant evaluations across the two mixed cases.

The verified \(D_B,D_C\) have \(h\)-degrees at most four and eight, and \(k\)-degrees at most three and four. Their resultant has \(h\)-degree at most forty. Forty-one distinct integer values for each sign prove both resultant identities, giving 82 further determinant evaluations.

The cleared sextic in the one-endpoint case has parameter degree at most eight. Its discriminant has parameter degree at most eighty. Eighty-one exact determinant evaluations prove the displayed factorization. The replay also checks all fourteen rational-root candidates for \(P_8\), the two remaining specialized squarefree degrees, and both finite-prime root exclusions.

A separate reconstruction by the root worker matched both mixed resultants and the final specialized factorizations. The W403 worker independently reviewed the endpoint parity classification, the scalar-square lemmas, and the shared-quadratic exclusions.
