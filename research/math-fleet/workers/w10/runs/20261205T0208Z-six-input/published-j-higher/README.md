# Third and fourth multiples on the twelve published five-mark configurations

Let \(R=(0,1)\) on \(y^2=(1+ax)(1+bx)(1+cx)\), where \(0<a<b<c\) are primitive positive integer slopes, and let \(T\) range over the four rational points of order dividing two. The twelve \(j\)-invariants and their two real branch orientations are identified in the preceding `published-j-origins` packet (manifest `e56d3f228ec3217025e8950be1fc492f660deebe7c395937b6cc7c1ce8dde72c`).

| Points | Coverage | Positive integer marks |
|---|---|---:|
| \(4R+T\) | Every primitive slope triple at any height on all twelve configurations | 0 |
| \(3R+T,\ T\ne0\) | Every primitive slope triple at any height on all twelve configurations | 0 |
| \(3R\) | Every configuration with \(r=\sqrt{1+a\,x(3R)}\le10^{100}\) whenever \(x(3R)\) is a positive integer | 0 |

Negation does not change an abscissa. The last row allows unrestricted larger factors and slopes. The unbounded set of integral third-multiple candidates is finite by the quartic reduction below; its exact enumeration above the displayed cutoff remains open.

## Why the fourth and translated third reduce to finite slope lists

Write \(d=abc,\ S=a+b+c,\ H=ab+ac+bc,\ \Delta=S^2-4H\). In monic coordinates \(X=dx,\ Y=dy\) the curve has coefficients \(H,dS,d^2\) in degrees 2, 1 and 0. The tangent gives \(X(2R)=\Delta/4\). If a prime \(\ell\) divides two slopes, primitivity makes the third a unit modulo \(\ell\), so \(\Delta\) is a unit. All three lower monic coefficients are divisible by \(\ell\).

For monic coefficients \(h,j,k\), doubling at \(X\) gives
$$
X(2P)=\frac{X^4-2jX^2-8kX+j^2-4hk}{4(X^3+hX^2+jX+k)}.
$$
If \(v_\ell(X)\le0\) and \(h,j,k\) are divisible by \(\ell\), the leading terms have strictly smaller valuations than all remaining terms in their respective polynomials. Consequently \(v_\ell(X(2P))=v_\ell(X)-v_\ell(4)\). Starting at \(2R\), every \(X(2^hR)\) for \(h\ge1\) has nonpositive valuation, so \(X(2^hR)/d\) is not integral. This includes the prime 2.

For a slope \(z\) with other slopes \(u,v\), the monic torsion coordinate is \(e_z=-uv\), and translation sends \(X\) to \(e_z+(e_z-e_u)(e_z-e_v)/(X-e_z)\). If \(\ell\mid z,u\) and \(\ell\nmid v\), then \(v_\ell(e_z)=v_\ell(u)>0\), \(v_\ell(e_z-e_u)>0\), and \(v_\ell(e_z-e_v)=v_\ell(u)\). For \(v_\ell(X)\le0\) the correction therefore has strictly higher valuation than \(e_z\). The normalized translated point has valuation \(-v_\ell(z)<0\). Integral untranslated powers of two require pairwise coprime slopes; translated ones require \(z\) coprime to both other slopes. The preceding all-height coefficient theorem gives exactly 75 unshifted and 16,128 eligible translated slots. All fourth multiples in these slots were evaluated twice, by the abscissa identities and by exact affine point addition. There were no positive integers. The valuation reduction holds at every power of two; the evaluations here are at the fourth multiple.

The secant through \(R\) and \(2R\) gives
$$x(3R)=8(S\Delta+8d)/\Delta^2.$$
When \(\Delta=0\), \(2R=-R\) and \(3R\) is infinity. At any common prime of two slopes, \(\Delta\) is a unit, so the displayed \(x(3R)\) is finite and integral locally. In normalized coordinates torsion translation is
$$x(P+T_z)=\frac{z-u-v-uv\,x(P)}{uv(1+z\,x(P))}.$$
At the common prime the numerator is a unit and the denominator is divisible by that prime, whichever slope is \(z\). A zero denominator gives infinity. Every positive integral translated third must therefore occur among the 75 pairwise-coprime triples. Its 225 slots were evaluated by both exact formulas and full point addition, with no positive integer.

## The unshifted third and signed square roots

For each \(z=a,b,c\), put \(U_z=1+4z(S-2z)/\Delta\). Direct polynomial identities give \(U_z^2=1+zx(3R)\) and \(U_a+U_b+U_c=-1\). If \(x(3R)>0\) is integral, the rational numbers \(U_z\) are integers, with strictly increasing magnitudes \(2\le r<s<t\). The two smaller signed roots must have the same sign, since otherwise \(|1+U_a+U_b|<s\). Hence \(t=r+s+\epsilon\), \(\epsilon\in\{-1,1\}\). Primitivity now fixes the potential mark as \(\gcd(r^2-1,s^2-1,t^2-1)\).

Fix the reduced real branch ratio \(B/C=c(b-a)/(b(c-a))\), \(D=C-B\). The integer-root equation is
$$
C(t^2-1)(s^2-r^2)=B(s^2-1)(t^2-r^2).
$$
For fixed \(r,\epsilon\) there is at most one \(s>r\), since the complementary ratio
$$
\frac{(r^2-1)(r+\epsilon)(2s+r+\epsilon)}
{(s^2-1)(s+\epsilon)(s+2r+\epsilon)}
$$
strictly decreases. Indeed \((2s+r+\epsilon)/(s+\epsilon)\) decreases and the other two denominator factors increase. This permits direct integer binary search without an upper bound on \(s\).

Let \(R_0=3r+\epsilon,\ S_0=3s+\epsilon\), and use \(P,Q\) below for a reduced numerator and denominator. Centering cancels the cubic and constant terms. Direct expansion gives
$$
H_4(R_0,S_0)+H_2(R_0,S_0)+\epsilon H_1(R_0,S_0)=0
$$
with
$$
\begin{aligned}
H_4(v,w)&=D w^3(w+2v)-C v^3(2w+v),\\
H_2(v,w)&=12(-D w^2+2Bwv+C v^2),\\
H_1(v,w)&=16((2B-C)v+(B+C)w).
\end{aligned}
$$
The 24 quartics \(H_4(1,w)\) are irreducible over the rationals by exact factorization.

## Certified rational approximation

Write \(k=C/D\), \(z=S_0/R_0>1\), \(F(z)=z^3(z+2)/(2z+1)\), and \(F(\alpha)=k\) with \(\alpha>1\). The centered equation yields
$$
|F(z)-k|\le [\,6z+(12+16/R_0)k\,]/R_0^2 .
$$
This follows by dividing by \(D(2z+1)\), using \(z^2/(2z+1)<z/2\), \(2Bz+C\le C(2z+1)\) and \(|2B-C|+(B+C)z\le C(2z+1)\). For \(R_0\ge100\), \(F(z)\ge z\) first yields \(z\le k(1+12.16/10000)/(1-6/10000)\). Substituting this upper bound into the error gives a rational bracket for both \(z\) and \(\alpha\), with endpoints \(l,u\) rounded outward in units of \(1/100\) and lower endpoint at least 1. Since \(F'(z)=6z^2(z+1)^2/(2z+1)^2\) is positive and increasing, one can take
$$
K=\left\lceil\frac{6u+12.16 k}{F'(l)}\right\rceil,\qquad |z-\alpha|\le K/R_0^2 .
$$
The constants range from 7 to 252. All endpoint operations use rational arithmetic. Direct search treats \(2\le r\le34\).

Reduce \(z=P/Q\), put \(g=\gcd(R_0,S_0)\), and \(R_0=gQ\). Necessarily \(|P/Q-\alpha|\le K/Q^2\) and
$$
H_4(Q,P)g^3+H_2(Q,P)g+\epsilon H_1(Q,P)=0.
$$
It suffices to take positive \(g\le\sqrt{(|H_2|+|H_1|)/|H_4|}\). Both congruence conditions modulo 3 and the reconstructed slopes, mark and ordinate are checked for all candidate solutions.

The first algorithm chooses convergents \(p_i/q_i\) with \(q_i\le Q<q_{i+1}\). In the basis of the \(i\)-th and preceding convergents write \((P,Q)=u(p_i,q_i)+v(p_{i-1},q_{i-1})\). The determinant estimate gives \(|v|<Kq_i/Q+Q/q_{i+1}\). If \(Q\le q_{i+1}/2\) and \(v\ne0\), necessarily \(Q\le 2Kq_i/(2|v|-1)\). The case \(v=0\) is the convergent itself. If \(Q>q_{i+1}/2\), using the next convergent as basis instead gives \(Q\le q_{i+1}\) and \(|v|<2K+1\). The enumerated intervals contain both cases. Convergents are certified by identical continued-fraction prefixes from two rational endpoints enclosing \(\alpha\) until the denominator exceeds twice the largest needed.

The independent replay uses no convergent coefficients. For each dyadic block \(L\le Q\le \min(2L-1,3\cdot10^{100}+1)\), it takes a rational center \(c\) with \(|c-\alpha|<1/(3\cdot10^{100}+1)^2\) and walks all Farey neighbors with \(|P/Q-c|\le(K+1)/L^2\), starting at the closest permitted-denominator fraction. Every eligible reduced fraction is included. This verifier enumerates every possible integer scale directly; its maximum scale bound was 770. It visited 333,176 fractions. The first algorithm retained 112,594 after its polynomial magnitude filter. Both returned zero hits.

Independent direct searches through \(r=3000\) agree in all 24 orientations. Five synthetic positive controls were recovered, including both signs and three smallest roots above 34; one gives \((a,b,c)=(3,8,35)\) with mark 1. Exact symbolic expansion verifies the signed-square and centered quartic identities.

## Remaining all-height Thue equations

Let \(O=m/n>C\) in lowest terms and \(f(T)=T(T-B)(T-C)\). The three slopes are proportional to the reciprocals \(1/O,1/(O-B),1/(O-C)\). On substituting these in \(U_a-1\), one gets \(H(O)/J(O)\), where
$$
\begin{aligned}
J(T)&=f'(T)^2-2f(T)f''(T)=-3T^4+4(B+C)T^3-6BC T^2+B^2C^2,\\
H(T)&=4(T-B)(T-C)(T^2-BC).
\end{aligned}
$$
Since \(U_a\) must be integral, the degree-four homogenizations satisfy \(J_h(m,n)\mid H_h(m,n)\). Their absolute resultant is \(2^{12}B^5C^5(C-B)^6\), obtained either symbolically or by evaluating \(J\) at the four roots of \(H\). At each prime dividing their gcd, at least one of \(m,n\) is a unit. The affine or reversed resultant Bézout identity thus bounds its valuation by that of the resultant. Consequently the nonzero \(|J_h(m,n)|\) divides this explicit fixed integer.

All 24 \(J\) are irreducible quartics, so the remaining search reduces to finitely many quartic Thue equations with signed right-hand sides dividing the corresponding resultants. The raw number of positive divisors ranges from 42,336 to 9,626,193,384,192. The packet records exact coefficients, resultants and their prime factorizations. These Thue equations have not been exhaustively solved.

## Reproduction

From this directory run `python fourth.py`, `python third.py 100`, `python farey_replay.py 100`, `python replay.py`, and `python thue.py`. The matching outputs are `fourth.json`, `third-100.jsonl`, `farey-100.jsonl`, `replay.json`, and `thue.json`. Inputs and predecessor manifests remain in their W10 packet directories.
