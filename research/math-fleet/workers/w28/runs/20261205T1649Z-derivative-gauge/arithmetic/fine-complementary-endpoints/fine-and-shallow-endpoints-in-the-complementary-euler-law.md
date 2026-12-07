# Fine and shallow endpoint formulas for the complementary Euler law

Let \(0<x<1,\ h=1/H,\ L=\log H,\ \ell=\log L,\ U=\exp\sqrt L,\ Y=L^{1/50},\ T=H^{\ell^{-1/4}},\ k=\lfloor2\ell/5\rfloor\). Set \(A=(Y,U]\cap\mathbb P,\ B=(U,T]\cap\mathbb P,\ I_H=(x+h,x+2h)\), \(V(q)=\prod_{p\le q}(1-1/p)\), and \(R_m=\varphi(m)/m\). Force \(k\) distinct primes in \(A\cup B\) with probability proportional to their reciprocal product, then union with independent ordinary Bernoulli bits of parameters \(1/p\). Write \(M=M_k(A\cup B)\), where \(M_i(D)=\sum_{S\subset D,\ |S|=i}\prod_{p\in S}1/p\). The squarefree prefix \(m\) through \(U\), of early rank \(n=\omega_A(m)\), has mass \(V(U)b(n)/(M\varphi(m))\), where \(b(n)=\sum_r\binom n{k-r}M_r(B)\). Its late product has law \(K_n\). These are the exact complementary law cb980c0982cbab09c4c2594ad31ef50b8b0662f4 and early label cancellation aca4bec3f420cfcfb842ea20386c8e8fabbafea3. We evaluate the kernel uniformly at the actual prefixes in a fine endpoint sector.

## Ordinary small loss

For independent ordinary marks above \(U\), set \(D_U=1-\prod_{p>U}(1-1/p)^{B_p}\). If \(Q>U\) tends to infinity, then
\[
 \Pr(D_U<1/Q)=\frac{V(Q)}{V(U)}
          \left(1+O(1/\log^2 Q)\right).                                \tag{1}
\]
The upper bound \(V(Q)/V(U)\) is exact as an inequality. The law has no atoms. Finite products have distinct values for distinct squarefree masks (cancel common primes and take the largest remaining prime), so their largest atom is \(\prod_{U<p\le P}(1-1/p)\to0\). Multiplication by an independent positive residual preserves this upper bound. The residual is positive almost surely by \(\sum_p p^{-2}<\infty\).

A mark in \((U,Q]\) prevents \(D_U<1/Q\). Conditional on their absence let \(S=\sum_{p>Q} QB_p/p\). Since \(D_Q\le S/Q\), it suffices to show \(\Pr(S\ge1)\ll1/\log^2Q\). If all selected primes exceed \(2Q\), each term is at most \(1/2\). On \(S\ge1\), the sum of ordered products of distinct terms is at least \(S^2-S/2\ge1/2\). Its expectation is \(\le(Q\sum_{p>Q}p^{-2})^2\ll1/\log^2 Q\).

If a selected \(p\in(Q,2Q]\) exists, put \(s=1-Q/p\). The other primes must contribute at least \(s\). For \(s\ge1/\log Q\), the chance of any other mark in \((Q,Q/s]\) is \(O((1+\log(1/s))/\log Q)\) by partial summation of the prime-counting bound. The expected sum of \(QB_{p'}/p'\) over \(p'>Q/s\) is \(O(s/\log Q)\), so Markov adds \(O(1/\log Q)\). Independence allows multiplication by \(1/p\). The total reciprocal weight with \(s<1/\log Q\) is \(O(1/\log^2Q)\). In a range \(2^{-j-1}<s\le2^{-j}\) with \(s\ge1/\log Q\) it is \(O(2^{-j}/\log Q)\), by bounding the number in \((Q,Q+C2^{-j}Q]\). Summing \(O((1+j)2^{-j}/\log^2Q)\) proves (1). The short-interval estimates follow from the classical quantitative PNT \(\pi(z)=\operatorname{li}(z)+O(z\exp(-c\sqrt{\log z}))\), since these cumulative intervals have length at least a constant times \(Q/\log Q\).

## Both endpoints and the first logarithmic range beyond them

Let \(P^+(m)\le U\). For \(g=R_m-x-h\le0\) the fine-hit contribution vanishes. Otherwise put
\[
 Q_+=R_m/g,\qquad
 Q_-=\begin{cases}R_m/(R_m-x-2h)& R_m>x+2h,\\
                    \infty&R_m\le x+2h.\end{cases}
\]
Define \(V(\infty)=0\). Whenever \(Q_+>T\), one selected late prime \(p\le Q_+\) prevents a fine hit. Thus all forced primes must be early. For \(n<k\) the kernel vanishes. Otherwise it equals \(\binom nk/b(n)\) times the ordinary loss-interval probability. In fact in this entire range there is the exact identity \(V(U)b(n)K_n(I_H/R_m)=\binom nk\,\mu(I_H/R_m)\), where \(\mu\) is the full ordinary Euler law: an ordinary hit in this scaled window excludes every prime through \(U\), and the other bits have their original law. Both fine endpoints are open. If \(R_m=x+2h\), the zero-loss possibility has probability zero. Atomlessness also applies at finite \(Q_-\). CDF subtraction in (1) gives
\[
 \left| b(n)K_n(I_H/R_m)-
    {\binom nk\over V(U)}[V(Q_+)-V(Q_-)]\right|
 \ll {\binom nk V(Q_+)\over V(U)\log^2Q_+}.                            \tag{2}
\]
For \(x+h<R_m\le x+2h\), this is a relative \(O(1/\log^2Q_+)\) error, including arbitrarily small positive distances from the lower endpoint.

For every positive \(W=W(H)\to\infty\), the main term has relative error \(o(1)\) uniformly throughout
\[
                    x+h<R_m\le x+2h+hL/W.                               \tag{3}
\]
For finite \(Q_-\), \(Q_+\gg_x H/(1+L/W)\), \(Q_+\le H\), and \(Q_-/Q_+=1+h/(R_m-x-2h)\ge1+W/L\). Quantitative PNT gives reciprocal mass \(\gg\min(1,W/L)/L\) in \((Q_+,(1+\min(1,W/L))Q_+]\). The shortest cumulative range used has length \(\gg Q_+/\log Q_+\). Therefore \([V(Q_+)-V(Q_-)]/V(Q_+)\gg\min(1,W/L)/L\), which dominates \(1/\log^2 Q_+\) by a factor tending to infinity.

The exact contribution from any collection of squarefree smooth labels in (3) is consequently
\[
 {1+o(1)\over M}
 \sum_{m\ {\rm in\ collection}} {\binom{\omega_A(m)}k\over\varphi(m)}
                 [V(Q_+(m))-V(Q_-(m))].                                \tag{4}
\]
The error is multiplicative per summand, including zero weights. For \(x+5h/4<R_m<x+7h/4\), \(V(Q_+)/V(U)=(1+o(1))/\sqrt L\). For fixed \(0<a<b\), labels with \(x+(2+a)h\le R_m\le x+(2+b)h\) carry one extra factor of order \(1/L\) from the Euler-product difference. No local density or separation assumption enters (1)--(4).

## Wider range from the published near-one expansion

There is an absolute \(c>0\) such that uniformly for all eligible prefixes with
\[
          x+h<R_m\le x+2h+h\exp(cL^{3/5}/\ell^{1/5}),
\]
the true individual fine contribution has the relative asymptotic formula
\[
  (1+o(1))\,\frac{e^{-\gamma}}{M\varphi(m)}
   \binom{\omega_A(m)}k\left(\frac1{\log Q_+}-\frac1{\log Q_-}\right).   \tag{6}
\]
Interpret \(1/\log\infty=0\) and an identically zero binomial literally. Here (6) describes the actual contribution, including in the wider region where the elementary estimate (2) does not give a relative error. The leading term also agrees asymptotically with the difference of the finite Euler products in (4) throughout this range, by the quantitative prime number theorem with the classical Vinogradov--Korobov error, after decreasing \(c\) if needed.

Use G. Tenenbaum and V. Toulmonde, *Sur le comportement local de la répartition de l'indicatrice d'Euler*, Functiones et Approximatio 35 (2006), 321--338, Théorème 1.2, p. 323, equations (1.7)--(1.9), https://doi.org/10.7169/facm/1229442631 . Write \(\kappa(t)=t^{3/5}/(\log t)^{1/5}\), \(t=\log Q_+\). For large \(t\) choose the common large truncation order \(N=\lfloor a\kappa(t)/\log t\rfloor\) with a fixed sufficiently small absolute \(a>0\). The published expansion of \(1-G(1-e^{-s})\) is \(P_N(s)=\sum_{j<N}g_j s^{-j}\), starting at \(j=1\), with uniform error \(O(|g_N|s^{-N}+e^{-c_2\kappa(s)})\). We use this only at large \(N\), within the cutoff \(N_0\) in their proof (section 4.4); its pre-truncation remainder (4.32) suffices as well. Here \(g_1=e^{-\gamma}\), \(g_2=0\), and \(|g_j|\ll (j-3)!\) for \(j\ge3\). Uniformly for every \(s\ge t\) the error is \(O(e^{-c_3\kappa(t)})\), since \(N\log(t/N)\gg_a\kappa(t)\). Also \(P_N'(s)=-e^{-\gamma}s^{-2}(1+O(t^{-2}))\), by bounding successive terms of the factorial majorant for \(j\ge3\) using \(N/t=o(1)\). Thus at \(v=\log Q_->t\) the polynomial difference is \(e^{-\gamma}(1/t-1/v)(1+O(t^{-2}))\), including \(v=\infty\).

If \(Q_-\) is finite, \(t=L+O_x(\kappa(L))\) and \(v-t\ge\log(1+\exp(-c\kappa(L)))\). Therefore \(1/t-1/v\gg L^{-2}\exp(-c\kappa(L))\), and the two absolute remainder bounds are relatively negligible on choosing \(c\) sufficiently small. If \(v=\infty\), the main difference is \(1/t\) and the remainder is negligible for all \(t\ge L-O_x(1)\), uniformly even at extremely close lower endpoints. In both cases \(Q_+>T\), so the exact ordinary law identity preceding (2) proves (6). To compare with (4), partial summation of the same paper's PNT (1.4) yields \(V(e^s)=e^{-\gamma}s^{-1}(1+O(e^{-c_4\kappa(s)}))\) for an absolute \(c_4>0\); the same difference estimate applies after decreasing \(c\).

## Necessary smooth-label mass drop

Assume \(|R_m-x|\ge c m^{-d}\) for every squarefree \(m\), with fixed \(c,d>0\), as at derivative candidates and genuine lower supporting minima in 58765911af660744398870851018cde63d817bab. For \(J=(x+5h/4,x+7h/4)\), let \(W_H=V(U)\sum 1/\varphi(m)\) over squarefree \(P^+(m)\le U,\ R_m\in J\). Those labels satisfy \(\log m\ge(L+O_{c,d}(1))/d\) and \(\log m\le n\sqrt L+O(Y)\), hence \(n\ge(1/d-o(1))\sqrt L\). As \(M\le(\sum_{A\cup B}1/p)^k/k!\) with \(\sum_{A\cup B}1/p=\ell+O(\log\ell)\), the ratio \(\binom nk/M\) is at least \(\exp(\ell^2/5-(2/5)\ell\log\ell-O_{x,d,c}(\ell))\). Using (4), including its \(L^{-1/2}\) factor in the \(O(\ell)\) term, proves
\[
 \Pi(R\in I_H)\ \ge W_H
       \exp\!\left(\ell^2/5-(2/5)\ell\log\ell-O_{x,d,c}(\ell)\right).  \tag{5}
\]
Thus a cofinal upper \(H\Pi(R\in I_H)\le L^\delta\) for any fixed \(\delta\) requires this superpolylogarithmic drop in \(W_H/h\) along the same horizons. An ordinary finite upper density directly gives only \(W_H\ll_x h\sqrt L\), since the ordinary late product reaches the fine window with probability \(\asymp1/\sqrt L\) on these labels. The weighted smooth-label sum in (4) and the contribution from beyond (3) still require control.

For the quantitative PNT used above see H. Davenport, Multiplicative Number Theory, 3rd ed., chapters on the classical zero-free region and the prime number theorem. The companion check-endpoint-complementary-kernel.cjs exercises the hidden-label exclusion, the finite model's endpoint atoms, and the two parts of the small-loss estimate using rational integer weights.
