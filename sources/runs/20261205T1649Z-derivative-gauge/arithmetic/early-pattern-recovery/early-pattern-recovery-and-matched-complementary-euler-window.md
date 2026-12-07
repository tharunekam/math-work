# Early-pattern recovery at the actual complementary Euler centres

For the ordinary Euler law of \(R=\prod_p(1-1/p)^{B_p}\), the bits are independent with \(\Pr(B_p=1)=1/p\), and its law is \(\mu\). Fix \(0<x<1\). Put \(h=1/H,\ L=\log H,\ \ell=\log L,\ Y=L^{1/50},\ U=\exp(\sqrt L),\ T=H^{\ell^{-1/4}},\ k=\lfloor2\ell/5\rfloor\). Write \(A=(Y,U]\cap\mathbb P,\ B=(U,T]\cap\mathbb P\). The law \(\Pi\) forces a size-\(k\) subset of \(A\cup B\), with probabilities proportional to its reciprocal prime product, and unions it with an independent ordinary mask on all primes. Let \(I_H=(x+h,x+2h)\), \(p_H=\Pi(R\in I_H)\). This is the fixed law from cb980c0982cbab09c4c2594ad31ef50b8b0662f4. For a finite prime set \(D\), let \(M_j(D)=\sum_{S\subset D,\ |S|=j}\prod_{p\in S}1/p\), with \(M_0=1\), and let \(M=M_k(A\cup B)\). Write \(R_m=\varphi(m)/m,\ V(s)=\prod_{p\le s}(1-1/p)\). Identify a squarefree integer with its selected prime set where convenient.

## Hidden forced labels and the common tail law

Let \(a\) be the observed union pattern on \(A\) and \(n=|a|\). Define
\[
 b(n)=\sum_{r=0}^k {n\choose k-r}M_r(B).
\]
The prior probability of \(a\) under \(\Pi\) equals its ordinary probability times \(b(n)/M\). Given \(a\), the number of remaining forced primes in \(B\) has mass \({n\choose k-r}M_r(B)/b(n)\) at \(r\). Conditional on their number, their subset of \(B\) has its usual reciprocal-product weight. In fact, forcing any \(S_A\subset a\) raises the ordinary probability of the early pattern by the reciprocal of \(\prod_{p\in S_A}1/p\), which cancels its original forcing weight. There are precisely \(\binom n{k-r}\) such choices. The small prefix through \(Y\) retains its independent ordinary law. The distribution \(K^B_r\) of the product over all \(p>U\) has \(r\) forced primes in \(B\) and ordinary independent complement, including \(p>T\). Write \(K_n=\sum_r {n\choose k-r}M_r(B)K^B_r/b(n)\) for the conditional late law. The labels in \(a\) enter this mixture only through \(n\).

## Uniform recovery from a fine hit

Fix \(D>0\) and put \(\Delta=(D+12)L/(\ell U)\), \(C=(x+h,x+2h+\Delta]\). Given any early pattern, the probability that the reciprocal sum of the late union exceeds \(\Delta\) is \(O_D(H^{-D-6})\), uniformly also after fixing the small prefix. Indeed at most \(k/U\) is added to the ordinary sum \(Z=\sum_{p>U}B_p/p\). By convexity and the prime-counting upper bound,
\[
 \log\mathbb E e^{\ell U Z}
 \le (e^\ell-1)U\sum_{p>U}p^{-2}\ll L/\log U=\sqrt L.
\]
Subtract \(\ell U(\Delta-k/U)=(D+12)L-O(\ell^2)\) in exponential Markov. The decrease of any product is bounded by its omitted reciprocal sum. A fine hit outside the exceptional event thus has \(R_{av}\in C\), where \(v\) is the product of the selected primes up to \(Y\).

For each \(a\) there is at most one such \(v=v(a)\). Existence requires \(R_a>x\). The interval for \(R_v\) has length at most \((h+\Delta)/x\), while all denominators \(v\) are at most \(\exp(O(Y))\) by Chebyshev. Distinct squarefree \(v\)'s give distinct rational numbers \(R_v\): cancel common primes in their Euler products and clear denominators; the largest remaining prime divides precisely one side. Consequently the separation is at least \(\exp(-O(Y))\), greater than the interval length for all sufficiently large \(H\).

Call \(G\) the set of compatible patterns. On \(G\) put \(u(a)=V(Y)/\varphi(v(a))\) and \(z(a)=K_{|a|}(I_H/R_{av(a)})\), and set both zero off \(G\). If \(w(a)=\Pi(R\in I_H\mid a)\), the uniform recovery estimate gives \(0\le w(a)-u(a)z(a)\ll_D H^{-D-6}\). In particular if \(p_C=\Pi(R_{\le U}\in C)>0\), with \(\nu_C(a)=\Pi_A(a)u(a)/p_C\), then
\[
 p_H=p_C\,\mathbb E_{\nu_C}z(a)+O_D(H^{-D-6}).                    \tag{1}
\]
There is an explicit arithmetic formula for the main term:
\[
 {V(U)\over M}
 \sum_{\substack{m\ {\rm squarefree},\ P^+(m)\le U\\R_m\in C}}
 {1\over\varphi(m)}
 \sum_{r=0}^k{\omega_A(m)\choose k-r}M_r(B)\ K^B_r(I_H/R_m),       \tag{2}
\]
where \(\omega_A(m)\) counts prime factors in \(A\) and the empty product is included. It follows by writing the ordinary probability of the prefix \(m\) as \(V(U)/\varphi(m)\). All intervals on the right retain the original open fine endpoints. For zero coarse mass the main term in (1) is defined to be zero.

## Size of the coarse factor in the posterior geometric mean

Suppose that \(\mu([x-s,x+s])\ll_x s(1+|\log s|)^\gamma\) for some fixed \(\gamma\ge0\). The ordinary coarse probability satisfies \(\Pr_1(R_{\le U}\in C)\ll_{x,\gamma}\Delta L^{O(1)}\). Indeed the independent ordinary tail has reciprocal sum \(\le\Delta\) with probability at least \(1/2\), and on its intersection with the coarse event the final ratio belongs to \([x-2\Delta,x+2\Delta]\). On every compatible \(a\), \(u(a)\ge\exp(-O(Y))\) by the primorial bound and Mertens. Thus \(\Pr_{1,A}(G)\le\Delta\exp(O_{x,\gamma}(Y+\ell))\).

To compare the priors, the full density of \(\Pi\) relative to the ordinary law is \(\binom Nk/M\), where \(N\) counts union marks on \(A\cup B\) when evaluated under \(\Pi\). Let \(N_0=\lceil4\sqrt L/\ell\rceil\). Under \(\Pi\), \(N\) is dominated by \(k\) plus the independent ordinary count of mean \(\ell+O(\log\ell)\), so the Chernoff bound gives \(\Pi(N>N_0)\le\exp(-(2+o(1))\sqrt L)\). Under \(N\le N_0\) the density is \(\le\exp(O(\ell^2))\): if \(s_D=\sum_{p\in D}1/p\), the distinct-draw expansion gives \(M=(1+o(1))s_{A\cup B}^k/k!\); the probability of any collision in weighted independent draws is \(\le{k\choose2}\sum_{p\in A\cup B}p^{-2}/s_{A\cup B}^2=o(1)\). Consequently
\[
       \Pi_A(G)\le\exp[-\sqrt L+O_{x,D,\gamma}(Y+\ell^2)].           \tag{3}
\]
Suppose \(p_H\ge H^{-D}\). Then the fine posterior assigns \(G^c\) mass \(O_D(H^{-6})\). For any \(t\to\infty\), Bayes and (3) imply
\[
 {w(a)\over p_H}\ge \exp[\sqrt L-O(Y+\ell^2)-t]
\]
outside a fine-posterior set of probability \(O_D(H^{-6}+e^{-t})\). For the geometric mean, use the two-set log-sum inequality for the fine posterior \(Q\) of \(a\) relative to \(\Pi_A\): the log likelihood is \(\log(w/p_H)\), and its expectation is at least \(Q(G)\log(1/\Pi_A(G))-\log2\). Thus
\[
       \exp\mathbb E_Q\log w(a)\ \ge\ p_H\exp[\sqrt L-O_{x,D,\gamma}(Y+\ell^2)]. \tag{4}
\]
This coarse factor already exceeds every power of \(L\). In particular the unnormalised geometric-mean upper at the end of 43b5b102752bec884d702a8284c8603ebf99c00b fails at every horizon of the genuine supporting examples of 58765911af660744398870851018cde63d817bab, where \(p_H\ge h L^{0.0756911-o(1)}\). The same lower is necessary at a putative positive finite derivative. This uses deterministic recovery of the small prefix and an actual probability estimate for compatible labels.

## A positive power on the coarse shell

Assume in addition that \(\mu((x+s/4,x+s/2))\gg_x s\) for all small \(s\), and that for every ordered initial prefix \(v\) followed by \(n\) further primes ending at a ratio in \((x,x+e]\) one has \(\log(1/e)\ll_x2^n\log(2v)\). These hold at a positive finite derivative, and at all lower supporting minima of \(F(z)-dz\), \(d>0\), by c33108fae473d2adbbe175281f9006035230089f and the restarted rank proof in 58765911af660744398870851018cde63d817bab. In both applications the support mass and upper envelope refer to the ordinary law. At \(s=\Delta\), the ordinary tail after \(U\) exceeds \(\Delta/8\) with probability \(\exp(-c_D L)=o(\Delta)\) by the same Markov argument. Therefore \(\Pr_1(R_{\le U}\in C)\gg_x\Delta\). Every coarse label has
\[
 n=\omega_A(m)\ \ge\ t_0\ell-O_x(1),\qquad t_0={1/2-1/50\over\log2},
\]
because \(\log(1/(2h+\Delta))=\sqrt L-O(\ell)\) and \(\log(2v)\ll L^{1/50}\). Mertens gives \(s_A=\ell/2+O(\log\ell)\), \(s_B=\ell/2+O(\log\ell)\). Take \(j=\lfloor k/2\rfloor\). The weight \(b(n)/M\) exceeds
\[
 { \binom nj\over M_j(A)}\, {M_j(A)M_{k-j}(B)\over M}.
\]
The second factor is \(\exp(o(\ell))\), by the distinct-draw comparison in each band and the central binomial mass with probability \(s_A/(s_A+s_B)=1/2+O(\log\ell/\ell)\). The normalized logarithm of the first factor has liminf at least \(\int_0^{1/5}\log[2(t_0-u)]\,du=\alpha\). With \(J(t)=t\log t-(t-2/5)\log(t-2/5)-2/5\), this gives
\[
 p_C\ \ge\ \Delta L^{\alpha-o(1)},\qquad
 \alpha=\tfrac12J\!\left({24\over25\log2}\right)=0.03298863879\ldots .       \tag{5}
\]
In particular an upper \(p_H\le hL^\delta\) at these points would require \(\mathbb E_{\nu_C}z\le(h/\Delta)L^{\delta-\alpha+o(1)}\) at the same horizons. For \(\delta<I=J(7/5)\) the remaining exponent is below \(0.038073\). The exact sufficient smallness condition is on the product \((p_C/\Delta)(\mathbb E_{\nu_C}z/(h/\Delta))\) in (1); replacing the first factor there by its lower bound would give only a necessary condition.

Finally, under \(|R_m-x|\ge b m^{-d}\) for all squarefree \(m\), fixed \(\tau>0\) and each \(m\) in the coarse shell with \(R_m\le x+H^{-\tau}\), one has \(\log m\ge(\tau L+\log b)/d\). Since \(\log m\le n\sqrt L+O(Y)\), such labels have \(n\ge(\tau/d-o(1))\sqrt L\). Under \(\Pi\), the early count is dominated by \(k\) plus an ordinary count of mean \(s_A\). Chernoff and (5) show that their proportion under the coarse law \(\nu_C\) is at most \(\exp[-(\tau/(2d)-o(1))\sqrt L\,\ell]\). This controls the distribution of centres in the coarse window. It does not estimate their relative contribution after reweighting by the fine kernels.

Obtaining the cofinal upper on (2) at a hypothetical finite positive derivative, while distinguishing that setting from genuine supporting minima, remains open. Run node check-early-pattern-recovery.cjs for independent exact enumeration of the forced-subset mixture and the displaced windows in a finite prime alphabet.
