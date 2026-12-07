# The third-order independent-product KL cost at attained totient ratios

Let the independent bits \(B_p\) have probabilities \(a_p=1/p\), put \(R=\prod_p(1-1/p)^{B_p}\) and \(R_m=\varphi(m)/m\). For real \(Y\to\infty\) write \(H=\log Y,\lambda=1/H\). Let \(Q\) be the whole mask conditioned on \(E=\{R_m(1-1/Y)\le R\le R_m\}\). All logarithms are natural.

**Theorem.** Uniformly for \(m\le Y^\beta\) for every fixed \(0\le\beta<1/3\),
\[
 \inf_{P\ {\rm product}}D(Q\Vert P)
   =\frac{\pi^2}{12H^2}-\frac{7\zeta(3)}{3H^3}+o_\beta(H^{-3}).
\]
The unique minimizer is the independent Bernoulli law having the marginals of \(Q\). This includes \(m=1\). Replace \(m\) with its squarefree radical throughout the proof. The order-two sharp TV and forward-KL calculation precedes this refinement. This paper computes the third-order improvement in forward KL.

## 1. Canonical baseline and scalar coefficients

Let \(C\) pin the bits through \(Y\) to the support of \(m\), with ordinary probability \(c=V(Y)/\varphi(m)\), \(V(Y)=\prod_{p\le Y}(1-1/p)\). Put
\[
 s_p=Y\log(p/(p-1)),\quad S=\sum_{p>Y}B_ps_p,\quad T=-Y\log(1-1/Y),\quad A=\Pr(S\le T).
\]
The posterior \(Q_0=Q(\cdot\mid C)\) pins this prefix and conditions the independent tail on \(S\le T\). Its KL to the hard-pinned product with ordinary tail is \(K_0=-\log A\). For the CDF \(F\) of \(R\), \(A=[1-F(1-1/Y)]/V(Y)\). A selected bit at \(p\le Y\) precludes the corresponding near-one hit up to a null boundary when \(p=Y\), by continuity of the Euler law.

Tenenbaum and Toulmonde's Theorem 1.2 and (4.1), (4.13), (4.18), (4.20), (4.26) give the coefficients \(g_i\) of the expansion of \(1-F(1-1/Y)\) in powers of \(\lambda\):
\[
 e^\gamma g_{k+1}=\sum_{j=0}^k {k\choose j}(1/\Gamma)^{(j)}(1)\alpha_{k-j},
 \qquad \sum_{j\ge0}\alpha_j t^j=\exp\left(\sum_{j\ge1}\frac{\Gamma^{(j)}(1)}{j}t^j\right)
\]
as formal series. With \(b=\gamma\) and \(z_i=\zeta(i)\), the first four \(\alpha\)'s are \(1,-b,b^2+z_2/2,-b^3-3bz_2/2-2z_3/3\), while the reciprocal Gamma derivatives are \(1,b,b^2-z_2,b^3-3bz_2+2z_3\), by Taylor expansion of \(\log\Gamma(1+t)\). The convolution gives \(e^\gamma(g_1,g_2,g_3,g_4)=(1,0,-z_2/2,4z_3/3)\). The strong PNT, e.g. their (1.4), gives \(V(Y)=e^{-\gamma}H^{-1}(1+O_N(H^{-N}))\) for every fixed \(N\) by partial summation. Consequently
\[
 K_0=z_2\lambda^2/2-4z_3\lambda^3/3+O(\lambda^4). \tag{1}
\]

## 2. Exact projection and the compact jump limit

For \(p>Y\), put \(q_p=Q_0(B_p=1)\), \(d_p=1-q_p/a_p\), and \(S^{(p)}=S-B_ps_p\). Let \(k_p=D(\mathrm{Ber}(q_p)\Vert\mathrm{Ber}(a_p))\). Deleting this bit gives exactly
\[
 d_p=(1-a_p)\Pr(T-s_p<S^{(p)}\le T)/A,\qquad 0\le d_p\le1. \tag{2}
\]
For finitely many bits, entropy to a product is entropy to the product of the marginals plus the sum of the marginal divergences. Both sides extend to countably many bits by exhausting finite coordinate sets and the increasing-sigma-field theorem for relative entropy. This proves uniqueness when the infimum is finite, and shows that the gain over (1) is exactly \(\sum_{p>Y}k_p\).

The W28 estimate (2) in *Local probabilities of the infinite Euler tail between consecutive integer thresholds*, Git blob c2c0dc3fb3b8278760133f0ec46ab78d59b5a577, gives \(\Pr(z<S\le z+\eta)\ll\lambda\eta\) at every \(z\) in a fixed small neighborhood of 1, \(\eta=Y^{-1/8}\). Its individual-jump estimate (3) gives \(\sum_{s_p\in I}a_p\ll\lambda\eta\) in any interval \(I\) of length \(\eta\) in that neighborhood. Both extend by tiling to widths from \(\eta\) to a fixed small constant. Its (4), or partial summation, gives \(\mathbb E\sum_{s_p\le u}B_ps_p\ll u\lambda\) for \(0<u\le1\). For real \(Y\), apply the integer-cutoff statements with \(\lfloor Y\rfloor\), preserving the prime set and rescaling jumps and widths by \(\lfloor Y\rfloor/Y\). An admissible exponent strictly between \(1/8\) and \(13/30\) handles the constant width changes. A possible overshoot of the endpoint 1 has length and prime mass \(O(1/Y)\).

By PNT, \(H\sum_{p>Y}a_p\delta_{s_p}\) tends vaguely on \((0,1]\) to \(ds/s\), moving the negligible overshoot to 1. Uniformly on compact subsets of \(0<u<1\), \(\Pr(S>u)/\lambda\to-\log u\). To see this, holding \(e>0\) fixed, two or more jumps above \(e\) have probability \(O_e(\lambda^2)\). Total jumps at most \(e\) exceed \(b>0\) with probability \(O(e\lambda/b)\). Sandwich by single-jump tails at \(u\) and \(u-b\), then send \(e\downarrow0\) and \(b\downarrow0\). Monotonicity yields uniform convergence on compacts. Deleting \(p\) changes each threshold probability by at most \(1/Y\). Since \(T=1+O(1/Y)\) and \(1-A=O(\lambda^2)\), uniformly over compact \(s_p\)-ranges in \((0,1)\),
\[
 d_p=\lambda L(s_p)+o(\lambda),\qquad L(s)=-\log(1-s).
\]
With \(a=a_p,d=d_p\), the cost \(k_p=a f(d)+(1-a)g(ad/(1-a))\), where \(f(d)=(1-d)\log(1-d)+d\), \(g(v)=(1+v)\log(1+v)-v\). The power series gives \(0\le f(d)\le d^2\) on \([0,1]\) and \(f(d)=d^2/2+O(d^3)\) near 0; \(0\le g(v)\le v^2/2\) for \(v\ge0\). Thus \(k_p\ll a_p d_p^2\), and for fixed compact \(J\subset(0,1)\) an interval,
\[
 \lambda^{-3}\sum_{s_p\in J}k_p \ \longrightarrow\ \tfrac12\int_J L(s)^2\,ds/s. \tag{3}
\]

## 3. Uniform integrability at the endpoints

For \(\eta\le s_p\le e<1/4\), the unselected \(p\)-component of the ordinary law gives \(A d_p\le\Pr(T-s_p<S\le T)\ll s_p\lambda\), by (2) and the concentration estimate. Each dyadic range of \(s_p\) carries total \(\sum a_p\ll\lambda\) by Chebyshev. Hence this sector costs \(O(e^2\lambda^3)\).

For \(s_p<\eta\), the reciprocal-prime weight is infinite. Let \(\mathcal V\) be generated by all bits with \(s_p\ge\eta\), with sum of jumps \(S_b\), and let \(I=1_{\{S\le T\}}\). The standardized small bits \(Z_p=(B_p-a_p)/\sqrt{a_p(1-a_p)}\) are orthonormal and independent of \(\mathcal V\). By Bessel and conditional least squares,
\[
 A^2\sum_{s_p<\eta}\frac{a_p d_p^2}{1-a_p}
 =\sum_{s_p<\eta}|\mathbb E[(I-\mathbb E(I\mid\mathcal V))Z_p]|^2
 \le \mathbb E\,\mathrm{Var}(I\mid\mathcal V)
 \le \Pr(1_{\{S_b\le T\}}\ne I).
\]
With \(w=\sqrt{\eta}\), this is at most \(\Pr(T<S\le T+w)+\Pr(S-S_b>w)\ll\lambda(w+\eta/w)=o(\lambda^3)\).

At the upper endpoint, \(\Pr(S>u)\ll\lambda(1+\log(1/u))\) for \(0<u\le1\): the jumps above \(u/2\) occupy \(O(1+\log(1/u))\) prime dyads each of reciprocal mass \(O(\lambda)\), while Markov on the smaller total costs \(O(\lambda)\). Thus (2) and \(T\ge1\) give \(d_p\ll\lambda(1+|\log t|)\) when \(1-s_p\in[t,2t]\), \(\eta\le t\le e\). Individual-jump concentration gives mass \(O(t\lambda)\) on each such bin. Dyadic summation costs \(O(\lambda^3 e(1+|\log e|)^2)\). The remaining \(s_p\ge1-O(\eta)\) use at most \(O(Y\eta+1)\) candidate integers \(p\asymp Y\) so their contribution is \(O(\eta+1/Y)=o(\lambda^3)\), including the real-\(Y\) endpoint.

Exhausting \((0,1)\) after (3) now gives
\[
 \sum_{p>Y}k_p=\zeta(3)\lambda^3+o(\lambda^3). \tag{4}
\]
Indeed the half-integral becomes \(\frac12\int_0^1\log^2(v)/(1-v)\,dv=\sum_{n\ge1}1/n^3\).

## 4. Transfer to the unrestricted whole mask

Write \(\xi=Q(C^c)\). W28's *An algebraic remainder at attained Euler ratios*, Git blob fed25ad37e5dbc5bba02798f36aef682ec1de57d, (1)–(2), gives
\[
 \Pr(E\cap C^c)\ll Y^{-(1-\beta)/2}\sqrt H,\qquad \Pr(E)\ge cA\gg Y^{-\beta}/H.
\]
The earlier canonical cylinder ends at \(P^+(m)\); a hit on this cylinder forces every additional prime through \(Y\) absent up to a null boundary. Thus \(\xi\ll Y^{-(1-3\beta)/2}H^{3/2}\), uniformly. For \(m=1\), \(\xi=0\).

Put \(K_*=K_0-\sum k_p\). The binary mixture inequality gives \(D(Q\Vert P)\ge(1-\xi)D(Q_0\Vert P)-h_2(\xi)\ge(1-\xi)K_*-h_2(\xi)\) for every product \(P\), retaining \(C\) as a binary mark. Both losses are \(o_\beta(H^{-M})\) for every fixed \(M\).

For an upper bound, let \(P_s\) be the product with each canonical prefix bit flipped with probability \(Y^{-3}\) and ordinary tail. Let \(P_J\) additionally change each \(s_p\in J=[e,1-e]\) to the pinned posterior marginal \(q_p\). These probabilities are positive on fixed \(J\) for large \(Y\). On \(C\), the log likelihood of the ordinary full law \(O\) against \(P_s\) equals \(\log c+O(Y^{-2})\); each discrepancy adds \(O(H)\) in magnitude. There are at most \(\omega(m)+N_Y\) such discrepancies, \(N_U=\sum_{p\le U}B_p\). Under \(O\), \(\mathbb E[N_U2^{N_U}]\ll(\log U)\log\log U\) by differentiating the finite Bernoulli generating product at 2. For \(U=C_1Y\) with fixed \(C_1\ge1\),
\[
 \mathbb E_Q[N_U1_{C^c}]\le4H\xi+2^{-4H}\mathbb E_O[N_U2^{N_U}]/\Pr(E).
\]
The prefix error is therefore \(o_\beta(H^{-M})\). Since \(dQ/dO=1_E/\Pr(E)\) and \(\Pr(E)(1-\xi)=cA\), \(D(Q\Vert P_s)=K_0+\log(1-\xi)+o_\beta(H^{-M})\).

For the compact tilt, a selected prime in \(J\) adds \(O_e(\lambda)\) to \(\log(dP_s/dP_J)\) in magnitude; an unselected prime adds \(O_e(a_p\lambda)\). These primes lie below \(C_eY\) with total reciprocal mass \(O_e(\lambda)\). The preceding count bound controls the \(Q\)-expectation of this tilt on \(C^c\) by \(o_{\beta,e}(H^{-M})\). On \(C\) its expectation under \(Q_0\) is exactly \(-\sum_{s_p\in J}k_p\). Thus \(D(Q\Vert P_J)=K_0-\sum_{s_p\in J}k_p+o_{\beta,e}(H^{-M})\). Combining fixed-\(e\) upper and uniform lower bounds and then taking \(e\downarrow0\) proves the theorem. Compact exhaustion avoids making any extremely small near-endpoint probability pay for off-canonical masks.

The result uses the archived Euler-tail local concentration near the integer threshold as well as the published scalar expansion. It leaves the existence of a finite positive first derivative open. The finite replay checks the Gamma convolution symbolically, enumerates exact Euler-mask hits, and tests the product-projection identity and conditional Bessel inequality.

Published source: G. Tenenbaum and V. Toulmonde, *Sur le comportement local de la répartition de l'indicatrice d'Euler*, Functiones et Approximatio 35 (2006), DOI 10.7169/facm/1229442631. Equation numbers refer to https://tenenb.perso.math.cnrs.fr/PPP/EulerLocal.pdf .
