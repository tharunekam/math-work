# All mixed formulas through pole order four on the three-mark Pell conic

On the primitive pencil \(a=n,\ b=3n+1,\ c=24n^2+12n+1\), use the full conic \(6n+1=s^2,\ 9n+4=t^2\) established in [the preceding classification](ThreeMarkPolynomialInputs.md). Let \(H\) be any rational function on \(2t^2-3s^2=5\) which gives a positive integral input and a square product at infinitely many positive integral Pell parameters.

* \(H\) is regular on the affine conic. Its common pole order \(d\) at the two geometric points at infinity is even.
* In all degrees, the rational square class of \(1+nH\) is a product of some of \(1+2n,\ 1+3n,\ 1+8n\).
* If \(d\le4\), then \(H\) is one of \(2,3,8,26+192n+288n^2\).

This allows arbitrary rational dependence on both marked square roots. At pole order at most four on the conic, the list includes every polynomial in \(s,t\) of total degree at most four, subject only to the conic relation.

## Integral points and odd roots

An extra finite pole of \(H\), together with the two points at infinity of the conic, would give at least three missing geometric points on an affine rational curve. Siegel's theorem precludes infinitely many integral \((s,t,H)\) on it. Hence \(H\) is regular on the affine conic. The two infinity points are conjugate over \(\mathbb Q\), so their pole orders agree for a nonconstant rational function. Write \(z=(t-2)/(s-1)\) and
\[
 D=2z^2-3,\quad S=2z^2-8z+3,\quad T=-4z^2+6z-6,\quad
 N=4z(z-2)(3-4z)/3.
\]
Then \(s=S/D,\ t=T/D,\ n=N/D^2\), and \(H=P/D^d\) with \(P\in\mathbb Q[z]\), \(\deg P\le2d\). The affine conic itself has endpoints \(D=0\) in this parameter. Its four \(n=0\) points have parameters \(0,2,3/4,\infty\).

Put \(F=(1+aH)(1+bH)(1+cH)\). For \(d>0\), its order of pole at each endpoint is \(3d+8\). If this is even, an independent square root of \(F\) would give four points above the two endpoints, contradicting Siegel. Thus \(F\) must be a square up to constant, and a single nonzero rational square specialization makes the constant a rational square. If the order is odd, the double cover branches at both endpoints. Infinite integral specializations would force genus zero, so Riemann–Hurwitz permits no further branch points. In either case every odd zero of \(A=1+nH\) away from the endpoints must also be a zero of \(B=1+bH\) or \(C=1+cH\).

Such a common zero lies over \(n=-1/2,-1/3,-1/8\). In the parameter \(z\) these give pairs of irreducible monic quadratics.

| Value of \(n\) | First quadratic | Second quadratic |
|---|---|---|
| \(-1/2\) | \(z^2-2z/3+3/2\) | \(z^2-2z+3/2\) |
| \(-1/3\) | \(z^2-3z+9/2\) | \(z^2-z+1/2\) |
| \(-1/8\) | \(z^2-8z/3+1/2\) | \(z^2-8z+9/2\) |

Each is strictly positive for \(z\le0\). The numerator \(A_*=D^{d+2}+NP\) has degree \(2(d+2)\) and leading coefficient \(2^{d+2}\). Its value at zero is \((-3)^{d+2}\). An odd \(d\) would give an odd real zero at a negative parameter, a contradiction.

For even \(d\), \(A_*=2^{d+2} Q U^2\) for a monic product \(Q\) of some of the six quadratics and a monic \(U\in\mathbb Q[z]\). Evaluating at the three finite \(n=0\) points shows that \(Q(0),Q(2),Q(3/4)\) must all be rational squares. Of the 64 subsets, exactly eight pass. They are precisely the subsets taking both or neither from each row of the table. Each full row is the numerator of one of \(1+2n,1+3n,1+8n\), normalized to be monic. The constants are fixed up to squares at \(n=0\), so this proves the all-degree square-class assertion.

## The quartic calculation

It suffices to represent every input of order at most four using \(d=4\), allowing endpoint cancellation. Constant heights were already classified. The representation \(A_*=64 Q U^2\) then has \(\deg U=6-\deg(Q)/2\). The three finite \(n=0\) values prescribe \(U\) up to independent signs; its leading coefficient is one. With four or more selected quadratics this determines \(U\) immediately. With two quadratics it leaves one rational parameter multiplying \(N\). Each resulting height has numerator \(P=(64 Q U^2-D^6)/N\).

Every odd zero of \(B\) lies over \(n=-1/2,0,-3/8\). The respective factor lists comprise the first row of the table, the four rational parameters at \(n=0\), and a single irreducible quartic \(8N+3D^2\) up to scalar. At the last value \(s^2=-5/4,\ t^2=5/8\) generate a biquadratic field. A specified odd root gives at most a quadratic equation in the free parameter. Roots forced identically by the first row, or a completely empty odd support, are treated by requiring the quotient of the \(B\) numerator by the corresponding product to be a square up to constant. This accounts for all possibilities when \(Q\ne1\).

When \(Q=1\), write \(A=U_c^2\) on the conic. Here \(U_c\) has order at most three. Normalize its value at \((1,-2)\) to 1. The other three \(n=0\) values are signs. Interpolate these four values by \(U_0=f_0+f_1s+f_2t+f_3st\). Regular functions on the conic that vanish at all four points are divisible by \(n\), since its four zeros are simple. Hence \(U_c=U_0+nK\) with \(K=k+\ell s+mt\). This gives
\[
 H=(U_0^2-1)/n+2U_0K+nK^2.
\]

At \(n=-3/8\), an odd root of \(B\) would require \(H=8\), hence \(U_c^2=-2\). The only roots there are \(\pm8st/5\). The coefficient of \(st\) in \(U_c\) at this fiber is \(f_3\), which has absolute value at most \(1/2\) by interpolation of signs. Thus this quartic cannot occur. At \(n=-1/2\), the two orbits have \(t=\pm s/2,\ s^2=-2\). The equation \(K=2U_0\) gives two rational linear conditions per orbit. At any of the \(n=0\) corners, an odd root of \(B\) requires \(H=-1\), one rational linear condition obtained using \(ds/dn=3/s,\ dt/dn=9/(2t)\). Every nonempty odd support of even size either leaves no solution, determines \(K\), or leaves one rational parameter. The checker solves these systems exactly.

The remaining case \(Q=1\) and empty odd support for \(B\) cannot supply a positive mark. It would give \(B=\lambda V^2\). At \(n=-1/3\) one has \(b=0,\ s^2=-1,\ t^2=1\), so \(\lambda\) is a square in \(\mathbb Q(i)\). Positivity at a successful specialization forces \(\lambda\) to be a rational square. For nonconstant \(H\), \(B/A\) tends to 3 at the endpoints, so its square root would give a square root of 3 in their residue field \(\mathbb Q(\sqrt6)\), which has none.

## Exact checks

For each remaining one-parameter square condition, divide the \(B\) numerator by its required odd factors. Let \(b\) be its top coefficient and \(b_i\) its successive coefficients in descending order. The roots of \(b\) are retained separately to cover degree drops. For \(b\ne0\), expand its reversed polynomial divided by \(b\) as the square of a power series with constant 1. With \(R_i\) denoting the \(i\)-th coefficient of that square root scaled by \((2b)^{2i}\),
\[
 R_i=(2b)^{2i-1}b_i-\tfrac12\sum_{j=1}^{i-1} R_jR_{i-j}.
\]
For degree \(2m\) all \(R_i,\ m<i\le2m\), must vanish. Univariate gcds bound the possible rational parameters. Successive coefficients can be dropped once the gcd has degree at most two because every candidate is checked in the full original product. Repeated factors and leading-degree drops are included.

The [verifier](verify-full-conic-inputs.mjs) solves 112 one-parameter systems, leaving 159 distinct candidate numerators, and checks the entire polynomial square identity for each. Exactly the four stated marks survive. An independent integer evaluation already rejects 153 of the other candidates at \(z=-3\) and the remaining two at \(z=3\). The two tests need not themselves be integral Pell parameters because they test a necessary rational-function identity.

~~~sh
node verify-full-conic-inputs.mjs
~~~
