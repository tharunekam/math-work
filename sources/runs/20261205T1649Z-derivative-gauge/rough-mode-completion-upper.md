# A sharp upper bound for a prescribed rough completion

Let \(X=\prod_p(1-1/p)^{B_p}\), where the independent bits have probabilities \(1/p\). Put \(w_p=\log(p/(p-1))\), \(R_n=\varphi(n)/n\) for squarefree \(n\), and \(M_Y=\prod_{p\le Y,\ B_p=1}p\). Fix \(0<x_-<x_+<1\), a bounded interval \(I\), and \(c>0\). All implied constants below can depend on these data.

Take \(x\in[x_-,x_+]\), \(Y\to\infty\), and any prefix \(n\mid\prod_{p\le Y}p\) with \(r=R_n\ge x\). Let \(y=\log(r/x)\). Starting just above \(Y\), select consecutive primes up to, but excluding, the first prime \(Q\) for which the cumulative sum including \(w_Q\) is at least \(y\). When \(y=0\), take the first prime above \(Y\). Set
\[
 m_0=\prod_{Y<p<Q}p,\quad s_0=\sum_{Y<p<Q}w_p,\quad
 L={\log(Q-1)\over w_Q}.
\]
Then \(s_0\le y\) and \(R_{m_0}\ge x/r\ge x_-\). Whenever \(\log H\ge cQ\),
\[
 \Pr\bigl(X\in x+H^{-1}I,\ M_Y=n\bigr)
   \ \ll\ {e^{-L(y-s_0)}\over \varphi(n)\varphi(m_0)\log H}.           \tag{1}
\]
The estimate also applies when \(x/r\) tends to 1. The primorial block \(m_0\) and its fractional shortfall \(y-s_0\) depend only on the prescribed low pattern and the target.

In particular, take \(n=1\) and \(H=m_0\) for fixed \(x\in(0,1)\). Quantitative Mertens gives \(Q=(1+o(1))Y^{1/x}\), by testing the cumulative sum at \((1\pm\epsilon)Y^{1/x}\), and \(\log m_0=(1+o(1))Q\) by the PNT. This defines an entirely arithmetic sequence with
\[
 Y=(1+o(1))(\log H)^x,\qquad
 \Pr(X\in x+H^{-1}I,\ M_Y=1)\ll_x {1\over H\log H}.                    \tag{2}
\]
The equivalences are uniform on the stated compact interval. At a finite positive derivative centre and for \(I\) of positive length, the conditional probability of this entire rough sector along (2) is \(O(1/\log H)\).

## The tilted low-prime weights

Write \(B=Q^2\), \(V(B)=\prod_{p\le B}(1-1/p)\). On primes \(p>Y\) tilt by \(\exp(L\sum B_pw_p)\); the resulting independent bits have odds \(u_p=e^{Lw_p}/(p-1)\). The normalizing product is finite for each \(L,Y\), since the logarithmic tail is \(O_L(\sum p^{-2})\). In this law let \(\pi_0\) denote the largest probability of any exact pattern on \((Y,B]\). It is attained by \(m_0\), because \(\log(p-1)/w_p\) is increasing and \(u_Q=1\). For any other low pattern \(m\) its probability divided by \(\pi_0\) is \(\prod_{p\mid D}\rho_p\), where \(D\) is the product of primes in the symmetric difference of its support with that of \(m_0\), and \(\rho_p=\min(u_p,1/u_p)\).

The patterns with \(D>H^{1/6}\) have total tilted probability at most
\[
 \pi_0\exp\left(-{\log H\over6\log Q}
          +\sum_{Y<p\le Q^2}\rho_p p^{1/\log Q}\right)
 \le\pi_0\exp\left(-{\log H\over7\log Q}\right)                       \tag{3}
\]
for sufficiently large \(Y\). To check the estimate, \(p^{1/\log Q}\le e^2\) throughout. Outside \([(1-\epsilon)Q,(1+\epsilon)Q]\) and below \(2Q\), \(\rho_p\ll Q^{-c_\epsilon}\) by the definition of \(L=(1+o(1))Q\log Q\). The omitted interval contains \(O(\epsilon Q/\log Q)\) primes when \(\epsilon>0\) is fixed and small. Above \(2Q\), \(\rho_p\ll Q^{1/2+o(1)}/p\). First let \(Q\to\infty\), then \(\epsilon\downarrow0\), obtaining \(o(Q/\log Q)\). Inequality (3) follows from \(\log H\ge cQ\). No uniform estimates for a growing collection of prime progressions are used.

## Recovering a low perturbation and an inserted high packet

Work under the tilted law on primes above \(Y\) with the original prefix \(n\) fixed. Denote the fine hit by \(E\). Given any realization in \(E\), insert a squarefree packet \(d\) made of absent primes from \((B,H^{1/60}]\), subject to \(d\le H^{1/6}\) and \(R_d\ge1/2\). Its insertion odds are \(\prod_{p\mid d}u_p\ge1/\varphi(d)\). The sum of these odds over the allowed packets is
\[
                         \gg{\log H\over\log Q}.                       \tag{4}
\]
Indeed, the ordinary packet sum before the two restrictions is the product of \((1-1/p)^{-1}\) over the available primes. Mertens bounds the product over the whole band below by a constant times \(\log H/\log Q\). Removing occupied primes multiplies it by their Euler ratio, which is at least the source ratio \(X\ge x_-/2\). Under the normalized ordinary packet weights each available prime is independently included with probability \(1/p\). The expectation of \(\log d\) is at most \((1/60+o(1))\log H\), by \(\sum_{p\le z}(\log p)/p\sim\log z\). The expectation of \(-\log R_d\) is \(O(1/B)\). Markov therefore preserves a fixed positive fraction when enforcing both restrictions. The empty packet can be discarded.

Fix only the resulting high configuration above \(B\), with Euler ratio \(T'\), after an insertion. Its compatible source pair \((m,d)\) with \(D\le H^{1/6}\) is unique. Indeed, the source value would be
\[
                   X=rR_{m_0}T'\,{R_m\over R_{m_0}R_d}.
\]
On any hit \(T'\ge x_-/4\), because the original high ratio is at least \(X\), and the inserted ratio is at least \(1/2\). Thus the last rational must lie in an interval of width \(O(H^{-1})\). Its numerator and denominator before reduction are each at most \(Dd\le H^{1/3}\). Two different such rationals are spaced by at least \(H^{-2/3}\). Equality of the rationals also forces equality of the pairs: the factors in \((Y,B]\) and \((B,H^{1/60}]\) are disjoint, and a finite signed relation among the factors \(1-1/p\) has all exponents zero, by taking the valuation at the largest prime still present.

For each fixed packet, changing its absent bits to present bits multiplies product probability by precisely its insertion odds. Sum this identity over packets and over fine low patterns. For each resulting high configuration the sum contains at most one compatible good low pattern and packet, and the low pattern has tilted probability at most \(\pi_0\). In conjunction with (4) this gives
\[
             \Pr_L(E,\ D\le H^{1/6})\ll\pi_0\,{\log Q\over\log H}.
\]
Estimate (3) is smaller than this bound, uniformly for \(\log H\ge cQ\).

## Removing the tilt

On the fine event the sum of the logarithmic jumps above \(Y\) is \(y+O(1/H)\), and \(L/H=o(1)\). Let \(Z_{>Y}=\mathbb E\exp(L S_Y)\), with \(S_Y=\sum_{p>Y}B_pw_p\) in the ordinary law. From the exact prefix weight \(V(Y)/\varphi(n)\) and the mode formula one obtains
\[
 {V(Y)\over\varphi(n)} e^{-Ly} Z_{>Y}\,\pi_0
   ={V(B)\over\varphi(n)\varphi(m_0)}e^{-L(y-s_0)} Z_{>B}.
\]
Here \(Z_{>B}=1+o(1)\) because \(L/B=O(\log Q/Q)\) and \(\sum_{p>B}p^{-2}=O(1/B)\). Multiplication by the tilted fine bound and \(V(B)\ll1/\log Q\) proves (1).

At cheaper patterns the right side of (1) can still be much larger than \(1/H\). For example a prefix with \(Y\asymp\log H\), polynomial-in-\(Y\) denominator, and \(R_n-x\asymp1/Y\) requires only \(O(1)\) further consecutive primes of size comparable to \(Y\) for the block \(m_0\). The upper bound excludes a specified arithmetic critical sector; it does not exclude finite positive density at \(3/4\), \(5/8\), or general interior centres.
