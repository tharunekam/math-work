# Two linear candidate inputs on the exceptional diagonal

For the primitive three-parameter family in ThreeParameterTwistedFamily.md and RationalShapeNineOrbits.md, neither of the two linear candidates adds a positive integral input on the entire diagonal \(j+1=\lambda\). The coefficient height and \(\lambda\) are unbounded. In conjunction with the off-diagonal census, this tests both candidates for every eligible rational shape and \(0<|j|\le50\). The only additional input in that range is Dujella's \(666\) at \((\lambda,h,j)=(3,1,4)\).

## The diagonal

Since \(j\) is integral, \(\lambda\) is an integer at least 2. Write \(\mu=\lambda^2-1,\ L=\lambda-1,\ N=2h+1\). Positive integral \((z,h)\) with \(z^2-\mu h^2=1\) are given by \(h=U_{k-1}(\lambda),\ k\ge1\), since the solution \((\lambda,1)\) is fundamental. The conditions from the family give \(\mu/\gcd(L,2)^2\mid h+1\).
Set \(P_0=L,\ P_1=(4h+1)L-2,\ P_{i+2}=2NP_{i+1}-P_i\), and \(S=(P_j+P_{j+1})/2\). Each prospective input \(x_\pm=(S-\lambda\mp2)/(2(\lambda\pm1))\) must be a positive integer and \(F_\pm=1+(\lambda\mp1)h(S-\lambda\mp2)/2\) must be an integer square.

For even \(\lambda\), \(h=-1\bmod\mu\). Substitution into the recurrence gives \(P_j=(-1)^j(\lambda-1+2\lambda j)\bmod4\mu\); hence \(S=(-1)^{j+1}\lambda\bmod2\mu\). On \(j=\lambda-1\) both candidate numerators are congruent to \(\mp2\) modulo their respective denominators. Only the minus candidate at \(\lambda=2\) can be integral. There \(F_-=12h^3+6h^2-3h+1\). The allowed \(k\) have \(k=4,5\bmod6\) by the height recurrence modulo 3. Modulo \(5,7,11,13\) the respective height periods are \(3,8,10,12\). Of the 40 possible classes modulo 120, successive square tests leave \(20,10,8,0\). The attached verifier checks the complete periods including their closing state.

## Real zeros for the square tests

For odd \(\lambda\ge3\), \(j=2a=\lambda-1\). All Chebyshev evaluations below are at \(N=2h+1\). Initial conditions and the recurrence give \(S=L T_{j+1}-(U_j+U_{j-1})\). Put \(W=U_a+U_{a-1}\), \(T=T_a\). The double angle identities give \(T_{2a+1}-1=(N-1)W^2,\ U_{2a}+U_{2a-1}=2TW-1\), and hence
\[
 F_+=(LhW-T/2)^2+1-T^2/4-Lh .
\]
In particular \(F_+>0\) throughout \(-1\le h\le0\).

For \(1\le m\le j+1\) let \(h_m=(\cos(m\pi/(j+1))-1)/2\). The sine formula gives \(S=(-1)^m\lambda\) at the interior nodes. At \(m=j+1\) the endpoint values \(U_j(-1)=j+1,\ U_{j-1}(-1)=-j\) give the same equation. Thus \(F_+(h_m)\) alternates between \(1-\mu h_m\) and \(1-Lh_m\). At each such point \(1-Lh_m/2\) is strictly between the two positive square roots since \(L+L^2/4<\mu\). If \(F_+\) were a polynomial square, its positive square root on the interval minus this affine comparator would therefore have at least \(j\) internal zeros and another at \(h=0\). Its degree is \(a+1<j+1\). For the minus sign, \(F_-(h_j)=1+(\lambda+1)h_j<0\) since \(h_j\le-3/4\). Thus neither \(F_+\) nor \((1+\mu h^2)F_-\) is a polynomial square, even over the reals with positive leading root. The extra factor is a square on every admissible Pell height.

## Uniform integer-square gap

Use \(t=4h\) and \(P_1=Lt+\lambda-3,\ P_{i+2}=(t+2)P_{i+1}-P_i\). The integer polynomials
\[
 f_+=16+Lt(P_j+P_{j+1}-2\lambda-4),\qquad
 f_-=(16+\mu t^2)[16+(\lambda+1)t(P_j+P_{j+1}-2\lambda+4)]
\]
are \(16F_+\) and \(256(1+\mu h^2)F_-\). Their degrees \(2d\) are respectively \(\lambda+1,\lambda+3\) with leading coefficient \(B_0^2\) for \(B_0=L,\mu\).

For the reciprocal variable \(s=1/t\) take \(\rho=1/(32(\lambda+2))\) and the weighted coefficient norm \(\|\sum a_i s^i\|_\rho=\sum |a_i|\rho^i\). The coefficients of \(s^iP_i(1/s)/L\) are bounded in absolute value by those of \((1+3s)^i\), using the recurrence and \((1+3s)^2-(1+2s)(1+3s)-s^2=s+2s^2\). Every normalized constant coefficient is 1. The intermediate polynomial \(w=s^{j+1}(P_j+P_{j+1}-2\lambda\mp4)/L\), with arguments \(1/s\), satisfies
\[
 \|w-1\|_\rho\le (1+3\rho)^{j+1}-1+\rho(1+3\rho)^j+5\rho^{j+1}<1/8,
\]
since \((1+3\rho)^{j+1}\le e^{3/32}<1.1\). Normalizing \(f_+\) adds at most \(4\rho^{j+2}\) and normalizing the second bracket of \(f_-\) adds at most \(2\rho^{j+2}\), followed by multiplication by \(1+16s^2/\mu\). Consequently \(\|s^{2d}f(1/s)/B_0^2-1\|_\rho<1/4\) for either sign.

Let \(G(t)\) be the polynomial part of the positive formal square root at infinity. The square-root binomial series gives \(\|G\|_1\le2B_0\rho^{-d}\) and \(\|f\|_1\le2B_0^2\rho^{-2d}\). A common coefficient denominator is \(D=(4B_0^2)^d\), because the denominator of \(\binom{1/2}{i}\) divides \(4^i\). Write \(P=DG,\ R=D^2 f-P^2\). Both have integral coefficients, \(R\ne0,\ \deg R<d\). For \(t>1+\|P\|_1+\|R\|_1\), the leading term of \(P\) gives \(P(t)>|R(t)|\), while the leading term of \(R\) ensures \(R(t)\ne0\). Two different positive integer squares cannot have difference this small, so \(f(t)\) cannot be a square.

The last threshold is at most \(9\lambda^4(256\lambda^5)^{\lambda+3}\), using \(B_0\le\lambda^2,\rho^{-1}\le64\lambda\) and the bounds above for \(P,R\). For \(\lambda\ge33\) this is at most \(\lambda^{7\lambda+26}\). The modulus \(M=\mu/4\) is even and \(U_{k-1}(\lambda)=k\lambda^{k-1}\bmod M\), since \(\lambda^2=1\bmod M\). Thus \(k\) must be odd and \(k=-1\bmod M\) from \(h=-1\bmod M\). The Pell recurrence gives \(h\ge\lambda^{k-1}\); indeed its successive ratios exceed \(\lambda\). Finally \(M-2>7\lambda+26\) for all \(\lambda\ge33\). These heights exceed the square-gap threshold.

## Exact remaining cases

For each odd \(3\le\lambda\le31\), the verifier computes \(P,R,D\) directly in \(h\), clearing reduced rational denominators. It tests every positive Pell height through the larger of
\[
 1+\lfloor(\|P_{<d}\|_1+\|R\|_1)/\operatorname{lc}(P)\rfloor,\qquad
 1+\lfloor\|R_{<\deg R}\|_1/|\operatorname{lc}(R)|\rfloor.
\]
All thirty signed cases have nonzero residual and zero additional inputs. The receipt gives the threshold, counts and denominator for each case, plus 323 independent direct recurrence checks of the completed square.

The conclusion concerns the two displayed linear functions of \(S\). An input outside these functions remains possible.
