# Quadratic polynomial base changes of the tangent family

Let \(U(v),X(v)\in\mathbb Q[v]\) both have degree two. If
\[
 (1+X)(1+(U+1)X)(1+U^2X)
\]
is a square in \(\mathbb Q(v)\), then \(X\) is affine in \(U\).

Consequently a quadratic polynomial base change of the primitive tangent family has no new quadratic input section with a rational ordinate. When such a section gives positive integral \(U\equiv3\pmod4\) and positive integral \(X\) at infinitely many distinct parameters \(U\), [AllRationalInputs.md](AllRationalInputs.md) leaves precisely
\[
 X=\frac{U-3}{4},\qquad X=U-2.
\]
The theorem concerns a rational ordinate over the parameter field. A nonconstant quadratic squarefree factor can still lead to square values on a Pell sequence of individual parameters.

## The shared factors

Put
\[
 A=1+X,\quad B=1+(U+1)X,\quad C=1+U^2X,\quad
 \phi(U)=U^2-U-1,\quad M=X-U+2.
\]
The identities
\[
 U^2B-(U+1)C=\phi(U),\qquad (U+1)M=B-\phi(U)
\]
show that every common factor of \(B,C\) divides both \(\phi(U)\) and \(M\). The factor \(U+1\) is coprime to \(\phi(U)\). Under the assumption that \(X\) is not affine in \(U\), the polynomial \(M\) is nonzero and has degree at most two.

A rational root shared by \(B,C\) would give a rational root of \(z^2-z-1\). Thus every nonconstant irreducible factor of their greatest common divisor has degree two.

A common root of \(A,B\) has \(U=0\). A common root of \(A,C\) has \(U=1\) or \(U=-1\).

## An irreducible quadratic \(A\)

If \(A\) is irreducible, it must divide \(B\) or \(C\), because its exponent in \(ABC\) is even. If \(A\mid B\), reduction modulo \(A\) gives \(U=0\). If \(A\mid C\), the quadratic field \(\mathbb Q[v]/(A)\) gives \(U=1\) or \(U=-1\). In each case \(A\) divides \(U-e\) for a rational constant \(e\). Their equal degrees make \(X\) affine in \(U\), contrary to the assumption.

## Two distinct rational roots of \(A\)

An affine change of parameter puts the roots at zero and one, giving
\[
 A=kv(v-1),\qquad
 U=hv(v-1)+(e_1-e_0)v+e_0,
\]
where \(h,k\ne0\), and \(e_0,e_1\) are distinct elements of \(\{-1,0,1\}\). Equal endpoint values would again make \(X\) affine in \(U\). Reversing the parameter interchanges the endpoints, leaving three unordered assignments.

If one endpoint value is zero, \(B\) has odd multiplicity at that endpoint and is nonzero at the other endpoint. Every other odd factor of \(B\) must divide \(C\), so has even degree by the preceding shared-factor argument. This would give \(B\) odd degree, contradicting \(\deg B=4\).

For the endpoint values \(-1,1\),
\[
 M=(v-1)((k-h)v-2).
\]
Every factor of \(M\) is linear over \(\mathbb Q\), so \(B,C\) are coprime. The polynomial \(B\) must therefore be a scalar times a polynomial square. But \(B(0)=1\) and \(B(1)=-1\), which is impossible.

## A double rational root of \(A\)

Move the double root to zero and scale the parameter so that
\[
 A=kv^2,\qquad X=kv^2-1,\qquad U=hv^2+v+\ell,
\]
with \(h,k\ne0\). The linear term of \(U\) is nonzero because \(X\) is not affine in \(U\).

Any common factor of \(B,C\) divides
\[
 M=(k-h)v^2-v+1-\ell
\]
and
\[
 F=k^2v^4+kv^2-1.
\]
The latter divisibility follows by reducing \(\phi(U)\) modulo \(M\). There is no rational linear common factor. If the quadratic \(M\) were an irreducible common factor, its distinct reflection \(M(-v)\) would also divide the even polynomial \(F\). These two quadratics are coprime. Their product has squared leading and constant coefficients. Comparing leading coefficients with \(F\) makes the proportionality constant positive, contradicting the constant coefficient \(-1\) of \(F\). Thus \(B,C\) are coprime.

The polynomial \(B\) is a scalar square. Its monic square root must be
\[
 q=v^2+\frac{v}{2h}-\frac1k.
\]
The cubic and linear coefficients give the displayed coefficients of \(q\). The constant equation gives \(\ell=-h/k\). The quadratic equation then gives
\[
 h=\frac14,\qquad \ell=-\frac1{4k}.
\]
For these values,
\[
 \frac{C}{k/16}
 =v^6+8v^5+\left(16-\frac3k\right)v^4
 -\frac{16}k v^3
 +\left(\frac3{k^2}-\frac{16}k\right)v^2
 +\frac8{k^2}v+\frac{16}k-\frac1{k^3}.
\]
Its forced monic cubic square root through the cubic coefficient is
\[
 r=v^3+4v^2-\frac3{2k}v-\frac2k.
\]
The quadratic coefficient of \(C/(k/16)-r^2\) equals \(3/(4k^2)\), which is nonzero. This contradicts the required scalar-square form of \(C\).

All cases have been exhausted. A rational square root of a polynomial has no finite pole, so the same argument applies when the ordinate was initially allowed to lie in \(\mathbb Q(v)\).

## The double-root case with arithmetic square specializations

There is a stronger arithmetic conclusion when \(1+X\) has a double root and \(X\) is not affine in \(U\). The squarefree part of the target polynomial has degree at least four. In particular it takes rational square values at only finitely many integral parameters \(v\), by Siegel's theorem.

Use the normalized double-root equations from the proof. Since \(B,C\) are coprime and of even degree, a squarefree part of total degree at most two would force one of \(B,C\) to be a scalar square.

For general \(h,k,\ell\), the forced monic cubic square approximation to \(C/(h^2k)\) is
\[
 r=v^3+\frac{v^2}{h}
   +\left(\frac{\ell}{h}-\frac1{2k}\right)v-\frac1{2hk}.
\]
The quadratic and linear coefficients of \(C/(h^2k)-r^2\) are
\[
 -\frac{h+4k\ell}{4hk^2},\qquad
 -\frac{h+2k\ell}{2h^2k^2}.
\]
They cannot both vanish for \(h,k\ne0\). Thus \(C\) cannot be a scalar square.

If \(B\) is a scalar square, the proof already gives \(h=1/4\) and \(\ell=-1/(4k)\). Direct computation gives
\[
 \operatorname{disc}_v(16k^2C)
 =-2^{22}k^{22}
 (65536k^4+6544k^3-16944k^2-409k+256).
\]
Every rational root of the quartic factor would have the form \(\pm2^j\), with \(-16\le j\le8\), by the rational-root theorem. All fifty candidates give nonzero values. Hence \(C\) is squarefree of degree six for every rational \(k\ne0\), contradicting the proposed squarefree degree at most two.

For the application of Siegel, write the target as a polynomial square times its rational squarefree part. At an integral parameter the reduced ordinate has a fixed denominator bound because its square is the value of a fixed rational polynomial. Clearing this bound gives integral points on the corresponding positive-genus curve.

## An arithmetic obstruction from complete reduction at 17

Write the two general quadratic polynomials as
\[
 U=a_2v^2+a_1v+a_0,\qquad
 X=b_2v^2+b_1v+b_0.
\]
Assume all coefficients are \(17\)-integral and
\[
 a_2b_2(a_2b_1-a_1b_2)
\]
is a \(17\)-adic unit. Then the target polynomial has squarefree degree at least four over \(\mathbb Q\). It therefore has only finitely many rational-square values at integral parameters.

Complete the square in \(U\). The linear coefficient of the transformed \(X\) is \(b_1-b_2a_1/a_2\), a unit. A unit scaling of the parameter then gives, after reduction,
\[
 U=av^2+b,\qquad X=cv^2+v+e,\qquad
 a,c\in\mathbb F_{17}^{\times},\quad b,e\in\mathbb F_{17}.
\]
There are \(16^2\cdot17^2=73984\) normalized tuples. Exact enumeration gives the following squarefree-degree counts.

| Squarefree degree | Tuples |
|---:|---:|
| 4 | 18 |
| 6 | 241 |
| 8 | 2618 |
| 10 | 18569 |
| 12 | 52538 |

The C++ verifier uses squarefree decomposition by successive exact polynomial quotients. The independent Python verifier uses the alternating degree sum of the derivative-gcd chain. Both enumerate every tuple.

To justify transfer to characteristic zero, the target's leading coefficient is a unit. After dividing by this coefficient, its monic rational factors have \(17\)-integral coefficients. If its squarefree part had degree at most two, reducing the square-factor decomposition modulo 17 would leave squarefree degree at most two. The complete residue calculation excludes this.

Run `python verify-quadratic-base-changes.py` for the exact symbolic identities, discriminant, and rational-root test. Run `python verify-quadratic-reduction.py` for the independent complete residue calculation. Compile `verify-quadratic-reduction.cpp` with C++17 and run the resulting executable for the second finite-field implementation. The elementary factor, parity, and double-root arithmetic arguments were independently reviewed by the W403 worker.
