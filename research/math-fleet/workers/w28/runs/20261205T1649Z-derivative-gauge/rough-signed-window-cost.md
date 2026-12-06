# Rough prime factors and fine signed totient windows

Let \(B_p\) be independent, with \(\Pr(B_p=1)=1/p\), \(w_p=\log(p/(p-1))\), \(X=\exp(-\sum_p B_pw_p)\), and \(S_Y=\sum_{p>Y}B_pw_p\). Write \(\mathcal R_Y\) for the event that \(B_p=0\) at every prime \(p\le Y\). Fix a compact \(J=[x_-,x_+]\subset(0,1)\). All probability statements below concern the ordinary Euler law.

## Unconditional probability of a macroscopic rough tail

Uniformly for \(x\in J\), as \(Y\to\infty\),
\[
 \log\Pr(S_Y\ge-\log x)=-(1+o_J(1))Y^{1/x}.                         \tag{1}
\]
Let \(Q=Y^{1/x}\), \(L=Q\log Q\) and \(y=-\log x\). Quantitative Mertens gives, uniformly,
\[
 \sum_{Y<p\le Q}w_p=\log\log Q-\log\log Y+o_J(1/\log Q)
                    =y+o_J(1/\log Q).
\]
Here the classical PNT with its zero-free-region error, partial summation, and \(w_p=1/p+O(p^{-2})\) suffice. For \(Y<p\le Q\), \(Lw_p\ge\log p\), so the logarithm of the \(p\)th exponential-moment factor is \(Lw_p-\log p+O(1)\). For \(Q<p\le2Q\) it is \(O(1)\). For \(p>2Q\), the inequality \(e^v-1\le ve^v\) and \(w_p\le1/(p-1)\) bound the logarithmic sum by \(O(L Q^{1/2+o(1)}\sum_{n>2Q}n^{-2})=o(Q)\). Thus
\[
 \log\mathbb E e^{L S_Y}-Ly
   =-\vartheta(Q)+\vartheta(Y)+o_J(Q)=-(1+o_J(1))Q.
\]
Chernoff gives the upper bound. For any fixed \(\epsilon>0\), selecting all primes in \((Y,(1+\epsilon)Q]\) gives a jump sum exceeding \(y\): the margin is \((\log(1+\epsilon)+o_J(1))/\log Q\). Its logarithmic probability is \(-\vartheta((1+\epsilon)Q)+\vartheta(Y)=-(1+\epsilon+o_J(1))Q\). Let \(\epsilon\downarrow0\).

## A signed window with a prescribed absence of small primes

For fixed bounded interval \(I\) with nonempty interior, put \(h=H^{-1}\) and \(E_H=\{X\in x+hI\}\). In particular \(I\) may lie entirely to either side of zero. There are constants \(C,c_0,Y_0>0\), depending only on \(J,I\), with the following bound. For \(Y_0\le Y\le(\log H)^A\), with fixed \(A>0\),
\[
 \Pr(E_H\cap\mathcal R_Y)
 \ \ge\ {c_0 h\over(\log H)^C}
         \exp\{-(\vartheta(p_0)-\vartheta(Y))\}.                       \tag{2}
\]
Here \(p_0\) is the first prime above \(Y\) for which selecting every prime from \(Y\) through \(p_0\) would send its Euler ratio down to or below the target \(t=x+O_I(h)\) defined next. For \(Y\to\infty\),
\[
                p_0=(1+o_{J,I,A}(1))Y^{1/x}.                          \tag{3}
\]
Indeed, with \(Q_t=Y^{1/t}\), the all-prime sums through \((1-\epsilon)Q_t\) and \((1+\epsilon)Q_t\) bracket \(-\log t\) for each fixed \(\epsilon>0\), by the quantitative Mertens estimate just used. Also \(Q_t/Y^{1/x}\to1\) uniformly since \(h\log Y=o(1)\). With \(Y=Y_0\) fixed, \(p_0\) is bounded uniformly in \(x,H\), by Mertens or divergence of the prime reciprocal sum. In particular (2) proves the unconditional denominator bound \(\Pr(E_H)\gg_{J,I} h/(\log H)^C\).

Choose a real \(a\) and \(\delta>0\) such that \([a-2\delta,a+2\delta]\) lies in the interior of \(I\). Put \(t=x+ah\). Start with the squarefree product \(n_0\) of all primes strictly between \(Y\) and \(p_0\), keeping all primes at most \(Y\) absent. Its Euler ratio \(r=\varphi(n_0)/n_0\) satisfies \(r>t\) and \(Q=r/(r-t)\ge p_0\). Its odds \(1/\varphi(n_0)\) are at least \(\exp[-(\vartheta(p_0)-\vartheta(Y))]\). The terminal range of prefixes will be \(t<r\le t+\delta h\). If the seed is already there it can be used alone. Otherwise the following finite tree gives a bound uniform even in a seed with a very small initial gap.

At a node put \(g=r-t>\delta h\), \(Q=r/g\). Inserting a prime \(p>Q\) gives \(g'=g(p-Q)/p\). If \(gQ^{-1/4}>2\delta h\), use all primes
\[
              Q+Q^{3/4}\le p\le Q+Q^{7/8}.
\]
All children have \(g'\ge gQ^{-1/4}/2>\delta h\). Their next threshold \(Q'=Q(p-1)/(p-Q)\) exceeds both the inserted prime and \(Q^{17/16}\) for \(Y_0\) large. Thus prime labels strictly increase. The outgoing weighted sum satisfies
\[
 \sum_p {g\over(p-1)g'}=
 \sum_p {p\over(p-1)(p-Q)}\ \ge c_1>0.                                 \tag{4}
\]
In fact each complete dyad \(U\le p-Q\le2U\) in the displayed range contributes \(\gg1/\log Q\), and there are \(\gg\log Q\) such dyads. The classical short-interval PNT gives \(\gg U/\log Q\) primes in each dyad. Only lengths at least a constant times \(Q^{3/4}\) are needed throughout this argument, comfortably above Huxley's \(7/12\) exponent. See D. R. Heath-Brown, *Prime numbers in short intervals and a generalized Vaughan identity*, Canad. J. Math. 34 (1982), 1365–1377, [DOI](https://doi.org/10.4153/CJM-1982-095-9).

If \(gQ^{-1/4}\le2\delta h\), use all primes for which \(\delta h/4\le g'\le\delta h/2\), then stop. The inverse is \(p=Q/(1-g'/g)\). Its interval lies between \(Q\) and \(2Q\) and has length \(\asymp Q\delta h/g\gg Q^{3/4}\). The terminal odds sum is consequently \(\gg \delta h/(g\log Q)\gg_{I} h/(g\log H)\). Before termination \(Q\ll_I H\). Growth by the power \(17/16\) bounds the number of nonterminal levels by \(D\ll_I1+\log\log H\). Starting at the seed gap \(g_0\), (4) and the terminal bound give total products of inserted odds at least
\[
 {c_2h\over g_0\log H}\min(1,c_1)^D\gg_{J,I}{h\over(\log H)^{C_1}}.
\]
This is backward induction on the remaining depth, with the factor \(g/g'\) in (4) accounting for the change of gap. Here \(g_0<1\); the direct-stop seed likewise satisfies the weaker last bound.

Each terminal product is a distinct squarefree integer because its increasing prime list recovers its unique tree path. All inserted primes are \(O_I(H)\), and all seed primes are below \(H^3\) for large \(H\), uniformly in the stated range with fixed \(A\). Select exactly a terminal pattern through \(H^3\). Its probability is \(V(H^3)/\varphi(n)\), with \(V(H^3)=\prod_{p\le H^3}(1-1/p)\gg1/\log H\). Independently, the later log-tail has mean \(O(H^{-3})\) by \(\sum_{n>H^3}n^{-2}\), and hence is at most \(\delta h\) with probability tending to one. The ratio decreases by at most this log-tail, so the completed product is in \(x+hI\). Summing these disjoint prefixes proves (2).

## Critical scale and the remaining linear question

For fixed \(c>0\) let \(Y=c(\log H)^x\) and \(\lambda=c^{1/x}\). The unconditional signed lower bound and the unconditional upper bound are
\[
 H^{-1-\lambda-o_J(1)}\ \le\ \Pr(E_H\cap\mathcal R_Y)
                  \ \le\ H^{-\lambda+o_J(1)}.                          \tag{5}
\]
The upper bound follows by applying (1) with \(x+(\sup I)h\), since on \(\mathcal R_Y\) the whole log-displacement is \(S_Y\). Changes \(O_I(h)\) in \(x\) do not alter \(Y^{1/x}\) by a relative amount of positive order. Normalization of the upper bound requires an actual lower bound for \(\Pr(E_H)\). In general, whenever \(\Pr(E_H)\ge H^{-1-o(1)}\), it gives
\[
          \Pr(\mathcal R_Y\mid E_H)
            \le \min(1,H^{1-\lambda+o(1)}).
\]
Estimate (2) with fixed \(Y_0\) supplies that hypothesis at every centre and window specified above. For \(c>1\) the conditional probability tends to zero at a power rate. If \(Y^{1/x}=o(\log H)\) instead, (2) gives actual fine-window probability at least \(H^{-1-o(1)}\) even with every prime through \(Y\) absent. If \(Y\le(\log\log H)^x\), it gives \(\gg h/(\log H)^{C'}\) for some \(C'=C'(J,I)\); bounded \(Y\) follow from the fixed seed. In particular, at a finite positive derivative centre, where \(\Pr(E_H)\asymp h\), no fixed polynomial saving in \(H\) is possible for the conditional rough sector throughout this subcritical range. A factor tending to zero more slowly is compatible with these bounds.

One can also track the displacement accumulated below several cutoffs without requiring all early bits to vanish. For fixed \(0<u\le1\) and \(\epsilon>0\), (1) yields
\[
 \Pr\!\left(S_{(\log H)^u}\ge-\log u+\epsilon\right)
    =\exp\{-(1+o(1))(\log H)^{e^\epsilon}\}.
\]
After conditioning on \(E_H\) this is still negligible by (2). Consequently, with conditional probability tending to one,
\[
 \sum_{p\le(\log H)^u} B_pw_p \ \ge\ \max\{0,\log(u/x)\}-2\epsilon .
\]
A finite grid in \(u\), followed by monotonicity, makes the assertion simultaneous on any fixed compact subinterval of \((0,1]\), with arbitrarily small fixed tolerance. The estimates locate the transition for macroscopic escape. They do not decide whether the subcritical sector, or the unrestricted signed window, has mass asymptotic to a positive multiple of \(h\).
