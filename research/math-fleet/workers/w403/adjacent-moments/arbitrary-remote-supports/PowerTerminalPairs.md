# Exact fixed masks at the only surviving power-of-two gap

For \(Q=2K\), the previous [even-order obstruction](EvenTerminalOrders.md) gives common minimum exponent one. There is also a uniform inversion with polynomial running time in the desired precision and \(\log K\), even though the relevant odd double factorial has \(K\) terms. Put \(D_A=(2K-1)!!\) and \(c_A=(D_A-1)/K\). Normalizing the top identity gives
\[
 S(K,D)-c_A-2D_A S(2K,E)=0,\qquad S(d,U)=(W_d(U)-1)/d.
\]
For an incoming bit at exponent \(e\), the smaller-side fixed mask changes the normalized left side by \(2^e W_{K+1}\), whose coefficient is odd. The larger-side changes it only by a multiple of \(2^{e+1}\). This determines the smaller-side mask first; the constant equation then determines the larger one at that bit.

The residues \(c_A\bmod 2^{A+1}\) stabilize as \(A\) grows. Indeed \(D_{A+1}=D_A^2 V\), with \(V=\prod_{i<2K,\ i\text{ odd}}(1+2K/i)\). In \((V-1)/(2K)\), terms from at least two factors are divisible by \(2K\). Its linear term \(\sum 1/i\) also is, by pairing \(i,2K-i\). Consequently
\[
 c_{A+1}-c_A\equiv(K/2)c_A^2\equiv0\pmod{2K},
\]
since \(c_A\) is even. The divided moment \(S(d,U)=\sum_{q\ge1}(d+1)_{q-1}e_q(U)\) is an integer polynomial in \(d\). Thus any precision \(H\) has one pair of limiting fixed masks in each orientation for every \(A\ge\max(4,H)\).

To evaluate without iterating \(K=2^A\) factors, start with \(P_0(Y)=1+2Y\) and form \(P_{n+1}(Y)=P_n(Y)P_n(Y+2^n)\). Then \(P_A(0)=D_A\). Every coefficient of \(Y^j\) is divisible by \(2^j\), so modulo \(2^L\) no degree \(j\ge L\) need be retained. This recurrence is the finite arithmetic used below.

## All pairs of power-of-two terminal orders

The same inversion works for every \(Q=2^rK,\ r\ge1\), even when the gap itself is not a power of two. Its factorial ratio is \(f_{A,r}=\prod_{i=0}^{r-1}D_{A+i}\), where \(D_n=(2^{n+1}-1)!!\) in the indexing of the preceding section. Only the first factor differs from one modulo \(2^{A+2}\). Hence \(\nu_2(f_{A,r}-1)=A+1\). With common fixed minimum \(h\), the two nonconstant terminal valuations are \(A+h\) and \(A+r+h\), so **every pair of distinct power-of-two terminal orders requires both fixed supports to contain exponent one**.

Put \(c_{A,r}=(f_{A,r}-1)/K\). The normalized equation is \(S(K,D)-c_{A,r}-2^r f_{A,r}S(Q,E)=0\), determining the smaller-side mask first at every bit. At a fixed precision \(H\), increasing \(r\) beyond \(H\) does not change its inputs modulo \(2^H\). Indeed the incoming factor \(D_{A+r}\) is one modulo \(2^{A+r+1}\). For \(A\ge\max(4,H)\), all mixed terms in the numerator product vanish after division by \(K\) modulo \(2^H\), and
\[
 c_{A,r}\equiv\sum_{i<r}2^i c_{A+i}\equiv(2^r-1)c_{\max(4,H)}\pmod{2^H}.
\]
The divided moments are stable too. Thus all pairs of powers with both \(A,r\ge\max(4,H)\) share one pair of fixed words per orientation. Their smaller-side word solves \(S(0,D)\equiv-c_{\max(4,H)}\bmod2^H\); here \(S(0,U)\) denotes the integer-polynomial continuation of the divided moment.

The [full power-pair replay](verify-one-sided-powers.cjs) checks 490 pairs of orientation and precision, 280 comparisons in the stable smaller order, and 180 comparisons in the stable separation, as well as direct double factorials. Its [receipt](one-sided-powers-check.json) includes the limiting physical masks through 40 bits.

## A sixth speed for widely separated power orders

Let $u$ be the least positive velocity of any affine collision ray with distinct power-of-two terminal orders. If the smaller order is $2^A$ and the larger is $2^{A+r}$, with **both $A,r\ge37$**, there must be **at least six distinct velocities at most $76u$**. This holds in both terminal orientations and allows arbitrary stationary marks and total cardinalities.

To see this, use the five-speed candidates and grading from [the unrestricted fifth-speed census](five-wide-check.json). Every speed tuple outside the surviving 50 had already failed by grade 76. For these remaining tuples use the two stationary prefix words forced above, then enumerate all admissible slope phases. At each dyadic lift retain every choice of distinct moving marks at that velocity compatible with the lower bits. In a phase exceeding the initial state cap, split on the complete nonempty five-bit starting mask, giving 31 cases. The code accepts an exclusion only when every branch exhausts its list of extendible prefixes. Failed exploratory runs at a resource cap give no exclusion.

The [exact replay](verify-distant-power-speeds.cjs) invokes the bounded-state [integer solver](verify-fifth-speed.cjs) with stationary masks computed for $A=r=49$. By the stabilization above it suffices to inspect the largest actually used precision, 37 bits. Of 1,604 orientation/phase pairs, 1,596 closed directly after 103,010 states. The remaining eight closed across 248 split branches and 150,745 states, for a total of 253,755. The [receipt](distant-power-speeds-check.json) records all 50 tuples and all 248 split branches. The conclusion constrains the positive velocities of a prospective affine collision. It leaves configurations with additional velocities and isolated collisions unresolved.
