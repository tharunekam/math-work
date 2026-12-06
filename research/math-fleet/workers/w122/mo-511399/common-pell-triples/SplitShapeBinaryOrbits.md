# Square factors and the exceptional rational Pell shape

In the three-parameter family put \(\lambda=u/v>1\) in lowest terms, \(\Delta=u^2-v^2\), \(h>0\), \(B=\Delta h/v^2\), \(K=(h+1)v^2/\Delta\). We assume \(B\) integral, \(z^2=1+Bh\), and \(\Delta/\gcd(u-v,2)^2\mid h+1\), the adjacency conditions from RationalShapeNineOrbits.md. At the adjacent inputs \(X_j=KP_j^2-1\), the first factor \(1+X_j\) has square class \(K\). The other first coefficient has \(1+BX_j\) square, and their cubic product is a square. Thus \(K\) square makes all three factors individually square at both neighbors. This also gives a rational half of their sum with the point over zero, as in the terminal group check.

## Square adjacent class

For \(K\) square put \(r=(\lambda-1)\sqrt K,\ s=(\lambda+1)\sqrt K\). These are positive integers. Indeed \((h+1)\gcd(u-v,2)^2/\Delta\) is both an integer and a rational square. Multiplying its positive integral square root by \((u\mp v)/\gcd(u-v,2)\) gives \(r,s\). The exact conditions become
\[
 h+1=rs,\qquad \lambda=(r+s)/(s-r),\qquad B=4h(h+1)/(s-r)^2\in\mathbb Z,\qquad 1+Bh=z^2.
\]
Conversely put \(t=\gcd(s+r,s-r)\); then \(v=(s-r)/t,\ u=(s+r)/t\). Since \(\gcd(\Delta,v)=1\), \(B\) integral implies \(v^2\mid h\). Also \((h+1)/(\Delta/\gcd(u-v,2)^2)=(t\gcd(u-v,2)/2)^2\) is an integer: for odd \(t\) both \(u,v\) are odd. The original fixed-height and adjacency tests follow.

Write \(r=gR,\ s=gS\) with \(R,S\) relatively prime. Integrality of \(B=4hRS/(S-R)^2\) gives \(A=4h/(S-R)^2\) integral. If \(h\) is a square, \(A=m^2\) for a positive integer \(m\). Then
\[
 (2gz)^2-[m(2h+1)]^2=4g^2-m^2 .
\]
Here \(g^2\le(h+1)/2,\ m^2\le4h\), so the magnitude of the right side is at most \(4h\). Both integer-square gaps adjacent to \([m(2h+1)]^2\) exceed \(4h\). Hence \(m=2g,\ B=4(h+1),\ h=(s-r)^2\). Equivalently \(r^2-3rs+s^2=-1\). For \(r>1\) Vieta's other root \((r^2-1)/s=3r-s\) lies strictly between 0 and \(r\); the terminal positive unequal pair is \((1,2)\). Reversing gives exactly the consecutive odd Fibonacci pairs \((1,2),(2,5),(5,13),\ldots\). This classifies every square height in the split-adjacent stratum without a bound.

## Every fixed difference is effective

Set \(d=s-r,\ n=s+r,\ D=d^2\). From the preceding formulas,
\[
 (8dz)^2=[2n^3-(3D+8)n]^2+D[(3D+16)n^2-4D(D+8)].
\]
For \(n>\max(4(d+1),\,D(3D+16)/3)\) the remainder is positive and smaller than \(3n^3\). Meanwhile \(2[2n^3-(3D+8)n]>3n^3\), since \(n^2>2(3D+8)\). The right side therefore lies strictly between consecutive squares. This bounds every \(r\) for a fixed gap \(d\).

The separate height and gap enumerations give the following counts.

| Scope | Enumeration | Non-Fibonacci split shapes |
|---|---:|---|
| \(h\le10^7\), all positive \(r<s\) | 81,361,103 divisor pairs; 61,355 integral \(B\) | Only \(r=25,s=105\) |
| \(s-r\le320\), all positive heights | 59,934 congruence classes; 3,466,038,911 admissible positions before 32 square tests | Only \(r=25,s=105\) |

For the gap search, \(d^2/\gcd(4,d^2)\) must divide \(h(h+1)\). The residues \(r\) modulo this integer describe the full congruence. For each one, the exact square test is on \(d^2+4h^2(h+1)\), using local conditions first and integer square roots on all ten survivors. Seven solutions remain, including the six Fibonacci gaps \(1,3,8,21,55,144\).

We also checked the distinct condition \(h+1=w^2,\ 2\le w\le10^6\), over all rational shapes. For every \(v^2\mid h\), necessarily \(\Delta\mid4w^2\) and \(u^2=v^2+\Delta\). We checked all 271,618,076 divisor positions and the exact remaining Pell condition. The only shape was \(u/v=3,h=35,B=280,z=99\). This last result is a bounded-height enumeration.

## The two full binary orbits at \(r=25,s=105\)

The exceptional row has \((\lambda,h,B,z)=(13/8,2624,4305,3361)\) and \(\sqrt K=40\). The congruence for the regular fourth input reads \(82\mid J(8J-13)\), \(J=j+1\). Thus \(j=57,81\bmod82\). We require the four marks to be distinct and positive.

For any positive \(x\) for which \((1+x)(1+4305x)\) is square, write \(1+x=d_0 p^2,\ 1+4305x=d_0 q^2\) with squarefree \(d_0\mid4304\). Thus \(q^2-4305p^2=-4304/d_0\). The unit \(\epsilon=5249+80\sqrt{4305}\) preserves the equation. Multiplying by an integral power of \(\epsilon\) reduces \(|q+p\sqrt{4305}|/\sqrt{4304/d_0}\) into \([\epsilon^{-1/2},\epsilon^{1/2}]\). The negative norm gives
\[
 d_0p^2\le 4304(5249+1)/(2\cdot4305).
\]
All squarefree divisors and bounded \(p\) yield precisely \((d_0,|p|,|q|)=(1,1,1),(1,25,1639)\). Simultaneous sign does not change \(x\); reversing the unit index covers the other relative sign. Thus the full binary abscissas are given by the two seeds and all integer \(k\), with \(p_k+q_k/\sqrt{4305}=(p_0+q_0/\sqrt{4305})\epsilon^k\) and \(x=p_k^2-1\).

For all 49 eligible charts \(|j|\le1024\), both binary orbits were tested for every \(|k|\le10^6\). The 196,000,098 positions give only the two adjacent positive inputs per chart and the zero control. The finite-field periods were computed until the initial ordered pair returned. Candidate indices surviving the primes were reconstructed using the original signed recurrence and checked by integer arithmetic. With \(m=4304/4305\), the smaller exponential coefficient of \(p_k\) is \((p_0-|q_0|/\sqrt{4305})/2=m/[2(p_0+|q_0|/\sqrt{4305})]\ge m/100>1/101\). Hence \(p_k>\epsilon^{|k|}/101\). Because \(\epsilon>10^4\), the binary-square sector is complete for every \(x\le10^{8,000,000}\) on every listed chart. Inputs in other square classes remain possible.

## An unbounded region in both indices

Write \(n=j+1,\ T=8S_j,\ Z=8D_j\), with \(T,Z\) starting at \(13,-8\) at \(n=0\), and \(C=(T^2-105)/64\). Set \(B=4305,H=2624,W=40Z/H,M=1377280\). For either choice of sign put
\[
 E=H(Tp\mp Wq),\quad G=H(\pm BWq-Tp).
\]
The norm identities are \(T^2-BW^2=105(1-1/B)\), \(p^2-q^2/B=1-1/B\). Expansion then gives
\[
 [8H(B-1)]^2[1+C(p^2-1)]=G^2+B(M^2-E^2).
\]
In particular the left side is an integer square whenever the input works. Here \(T+W\sqrt B=(13-5\sqrt B/41)\epsilon^n\). The minus choice in \(E\) is a positive trace depending only on \(n-k\), the plus choice a positive trace depending only on \(n+k\). Both exponential coefficients are positive since \(13>5\sqrt B/41,\ p_0>|q_0|/\sqrt B\). At relative indices \(-1,0,1\) the four trace triples are

| \(p_0\) | Sign in \(E\) | Relative trace values |
|---:|---|---|
| 1 | − | 293670528, 34432, 67796608 |
| 1 | + | 284853248, 33792, 69895168 |
| 25 | − | 14457308160, 1377280, 1377280 |
| 25 | + | 5786240, 328320, 3440917120 |

A positive trace is strictly convex on the real line in its index. These triples show that \(E=M\) occurs only on the second seed with minus sign at indices 0 or 1, giving \(k=j+1,j\).

Let \(a=|n|,\ b=|k|,\ e=|a-b|\) and choose the sign giving the relative index of magnitude \(e\). Positivity gives \(E\le M\epsilon^e\) from its value at zero. Also \(T>\epsilon^a\) and \(p_k>\epsilon^b/101\). For \(a,b\ge1\), \(a+b-e\ge2\), so
\[
 G=H(B-1)Tp-BE>10^5\epsilon^{a+b},
 \qquad |B(M^2-E^2)| < 9\cdot10^{15}\epsilon^{2e}.
\]
If \(a+b\ge2e+3\), the remainder has magnitude less than \(G\). A nonzero remainder is impossible between neighboring integer squares. Consequently the only positive binary inputs in the entire region \(3\min(a,b)\ge\max(a,b)+3\) are the two neighbors. If \(e\le681\) lies outside the region, \(a+b<2e+3\) gives \(a,b<(3e+3)/2\le1023\). This remainder is inside the finite signed search. Thus the **entire unbounded strip** \(||j+1|-|k||\le681\) likewise has only the two neighbors as positive binary inputs. The fixed zero control is separate.

The verifier also checks the signed trace identity on 2,500 small triples, and tests a short rational elliptic group ball at \(j=-25\) including a verified half of the adjacent section plus the zero-input point. Its 188 words and 752 torsion-translated tests give no further positive integer. This finite group computation does not assert a full rational basis.


## The fixed square factor for all integral shapes

For every integer \(\lambda\ge2\), the only eligible Pell height with \(h+1\) square is \((\lambda,h)=(3,35)\). Write \(h=U_{k-1}(\lambda)\) for the Chebyshev polynomial of the second kind, with \(U_{-1}=0,\ U_0=1\), and let \(T_m\) denote the first kind. Let \(\mu=\lambda^2-1,\ M=\mu/\gcd(\lambda-1,2)^2\). The condition is \(M\mid h+1\).

First suppose \(k=2m+1\). Then \(h+1=2T_m U_m\). For even \(m\), \(T_m,U_m\) are odd, hence the product is 2 modulo 4. For \(m=2l+1\), \(T_m\) is divisible by \(\lambda\) and \(U_m\) by \(2\lambda\). Moreover \(\gcd(T_m,U_m)=\lambda\), since \(U_m=T_m+\lambda U_{m-1}\) and \(T_m^2-(\lambda^2-1)U_{m-1}^2=1\). Consequently both \(T_m/\lambda\) and \(U_m/(2\lambda)\) are squares if \(h+1\) is. The double angle formula gives \(U_m/(2\lambda)=U_l(2\lambda^2-1)\), term \(l+1\) of the Lucas sequence with parameters \(4\lambda^2-2,1\). Mignotte and Pethő's square-term theorem forces \(l+1\le3\): the sole exceptional parameter 338 would require \(\lambda^2=85\). At \(l=1,2\) the terms are \(4\lambda^2-2\) and \((4\lambda^2-2)^2-1\), both strictly between consecutive squares. Thus \(k=3,\ h=4\lambda^2-1\). Then \(M\mid4\lambda^2\) and \(\gcd(M,\lambda)=1\) imply \(M\mid4\), giving \(\lambda=3\) only. [Mignotte and Pethő, JTNB 5 (1993), pp. 333–341](https://www.numdam.org/item/JTNB_1993__5_2_333_0/)

If \(k=2m\), an odd \(\lambda\) would give even \(M\) and even \(h\), impossible. For even \(\lambda\), the exact identity
\[
 h+1=(U_m+U_{m-1})(U_{m-1}-U_{m-2})
\]
has two positive coprime odd factors. Their difference is \(2\lambda U_{m-1}\). The first is coprime to \(U_{m-1}\) and congruent to \(1\) or \(-1\) modulo \(\lambda\), using consecutive terms \(U_i\bmod\lambda\). Thus \(U_{m-1}-U_{m-2}=X^2\) with \(X\) a positive integer. Put \(Y=U_{m-1}+U_{m-2}\); the norm identity for consecutive Chebyshev terms gives
\[
 (\lambda+1)X^4-(\lambda-1)Y^2=2.
\]
The two coefficients are positive and odd. Yuan and Li's Theorem 1.4 gives at most one positive solution, and \((X,Y)=(1,1)\) already works. Hence \(m=1\). The resulting \(h=2\lambda\) fails \(\lambda^2-1\mid2\lambda+1\) for every even \(\lambda\ge2\), checking \(\lambda=2\) separately. Finally \(35+1=36\) and \(99^2=1+280\cdot35\) verify the surviving row. The restriction to integral shapes in this theorem leaves the stated \(w\le10^6\) computation for general rational shapes unchanged in scope. [Yuan and Li, Acta Arith. 139 (2009), Theorem 1.4](https://doi.org/10.4064/aa139-3-6)
