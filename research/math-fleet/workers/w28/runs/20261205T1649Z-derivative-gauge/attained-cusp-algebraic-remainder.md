# An algebraic remainder at attained Euler ratios

Let \(X=\prod_p(1-1/p)^{B_p}\), with independent \(\Pr(B_p=1)=1/p\), and let \(F\) be its continuous distribution function. For a squarefree \(m\) put \(r=R_m=\varphi(m)/m\), write \(r=a/b\) in lowest terms, and put \(y=P^+(m)\), with \(P^+(1)=1\). Let \(\varepsilon=1/H\), and write \(K_H=6\log H/\log\log H\) for large \(H\).

**Theorem.** Whenever \(\varepsilon y<1\), uniformly in \(m\) and sufficiently large \(H\),
\[
 \begin{aligned}
 0\le{}&F(r)-F(r(1-\varepsilon))
       -\frac{1-F(1-\varepsilon)}{\varphi(m)}
       \ll \sqrt{\frac{b}{r}\,\varepsilon K_H},\\
 0\le{}&F(r/(1-\varepsilon))-F(r)
       \ll \sqrt{\frac{b}{r}\,\varepsilon K_H}.
 \end{aligned} \tag{1}
\]
The coefficient is exact on the single event fixing all prime bits through \(y\) to the support of \(m\). Both remainders come entirely from other low-bit patterns. At a fixed \(r\), an absolute left width \(h\) corresponds to \(\varepsilon=h/r\); the main term is \([1-F(1-h/r)]/\varphi(m)\). An absolute right width \(h\) corresponds to \(\varepsilon=h/(r+h)\).

Consequently for every fixed \(0<\delta<1\) both errors in (1), uniformly over \(m\le H^\delta\), are
\[
 O\big(H^{-(1-\delta)/2}\sqrt{\log H}\big).
 \tag{2}
\]

### Exact coefficient and cutoff

Put \(V(y)=\prod_{p\le y}(1-1/p)\) and \(T_y=\prod_{p>y}(1-1/p)^{B_p}\). The event \(C_m\) that the selected prime factors through \(y\) are exactly those of \(m\) has probability \(V(y)/\varphi(m)\). On this event \(X=rT_y\). On the other hand, \(X\ge1-\varepsilon\) requires every bit at primes up to \(y\) to be zero when \(\varepsilon y<1\): a selected \(p\le y\) would already give \(X\le1-1/p<1-\varepsilon\). Independence and continuity therefore give
\[
 \Pr(C_m,\ r(1-\varepsilon)<X\le r)
 =\frac{V(y)}{\varphi(m)}\Pr(T_y>1-\varepsilon)
 =\frac{1-F(1-\varepsilon)}{\varphi(m)}.
\]
The event \(C_m\) has no contribution to \(r<X\le r/(1-\varepsilon)\). This proves nonnegativity in (1). For \(m=1\) both remainder terms are identically zero.

### Uniform bound for the other patterns

Take \(Z=H^3\) and let \(R_n\) be the prefix at \(Z\), so \(n\) is squarefree and \(X=R_n T_Z\). The cutoff assumption implies \(y< H\le Z\). The mean of \(1-T_Z\) is at most \(\sum_{p>Z}p^{-2}\ll H^{-3}\). Except with probability \(O(H^{-2})\) we have \(T_Z\ge1-\varepsilon\). A full hit on either side in (1) then gives
\[
 (1-\varepsilon)r\le R_n\le r/(1-\varepsilon)^2,
 \qquad |R_n-r|\le4r\varepsilon
\]
for all sufficiently large \(H\). The prefix has mass \(V(Z)/\varphi(n)\). Its rank has mean \(O(\log\log H)\), so the elementary Bernoulli bound \(\Pr(\omega(n)>K_H)\le (e\,\mathbb E\omega(n)/K_H)^{K_H}\) is \(O(H^{-3})\).

Fix a remaining hit with \(\omega(n)\le K_H\) lying outside \(C_m\). No ordered prefix \(v\) of \(n\), including \(n\), can equal \(m\): the prefix ending at the largest prime of \(m\) would then have exactly the required bits through \(y\). Distinct squarefree labels have distinct Euler ratios, by cancelling common primes and taking the valuation at the largest remaining prime. Thus for each such \(v\),
\[
 |R_v-r|\ge1/(bv).
\]
This separation is needed only for the ordered prefixes, not for all the divisors selected below.

Put \(E=(br K_H\varepsilon)^{-1/2}\). If \(E\le1\), the claimed uniform bound already exceeds one. Suppose \(E>1\). Then \(4r\varepsilon<1/(2bE)\) for all large \(H\), since \(8br\varepsilon E<8/K_H\). In particular \(n\ge E\). Before the ordered prime product first reaches \(E\), write \(v<E\) for its value immediately before a prime \(q\). The separation estimate and \(R_v\ge R_n\) force \(R_v>r\); hence
\[
 \frac1{bv}\le R_v-r\le4r\varepsilon+(R_v-R_n)
                   \le4r\varepsilon+K_H/q.
\]
It follows that \(q\le 2bK_H v\). Every pair of consecutive divisors of that first prefix product has ratio at most \(T=2bK_H\). To see this, start with \(v=1\); if \(\bigcup_{d\mid v}[d,Td]\) covers \([1,Tv]\), adding the dilates by a prime \(q\le Tv\) covers \([1,Tqv]\). Thus there is a divisor \(d\) of \(n\) with \(E\le d\le D=2bK_H E\). Choose one such \(d\) deterministically, and write \(u=n/d\).

For a fixed retained \(u\) put \(t=r/R_u\); necessarily \(t\ge r\). The possible \(R_d\) lie between \(t(1-\varepsilon)\) and \(t/(1-\varepsilon)^2\), an interval of length \(O(t\varepsilon)\). In a dyad \(Y\le d\le2Y\), distinct Euler ratios have spacing at least \(1/(4Y^2)\) because their reduced denominators divide the distinct labels. There are \(O(1+t\varepsilon Y^2)\) possible \(d\)'s, each with \(1/\varphi(d)\ll1/(tY)\). The sum of their reciprocal totients over all dyads intersecting \([E,D]\) is consequently
\[
 \ll \frac1{tE}+\varepsilon D
 \le \frac1{rE}+2bK_H\varepsilon E
 \ll\sqrt{\frac{b}{r}\,\varepsilon K_H}.
\]
Since \(n\) is squarefree, \(\varphi(n)=\varphi(u)\varphi(d)\), and
\(V(Z)\sum_{u\mid\prod_{p\le Z}p}1/\varphi(u)=1\).
Summing over \(u\) and absorbing the two exceptional probabilities proves (1).

For (2), \(b\le m\) and \(r^{-1}=m/\varphi(m)\ll\log\log(3m)\). For completeness, bound the inverse Euler factors at \(p\le\log m\) by Mertens' theorem and those at larger \(p\mid m\) by a constant, using \(\#\{p\mid m:p>\log m\}\le\log m/\log\log m\). For \(m\le H^\delta\), the cutoff condition holds automatically, and substitution into (1) gives (2).

### Relation to the published estimate and the odd law

Vincent Toulmonde, “Module de continuité de la fonction de répartition de \(\varphi(n)/n\),” *Acta Arithmetica* **121** (2006), 367–402, Theorem 1 (p. 370), uses \(0<\varepsilon<1/3\), \(t\in\mathcal A(\varepsilon)=\{\varphi(n)/n:1\le n\le H^{1/8}\}\), and \(L(H)=\exp\sqrt{\log H\log\log H}\). His two additive errors, for the same relative left and right windows as (1), are \(O(L(H)^{-1/5})\). His first remark also permits any fixed support exponent below \(1/4\) and any fixed error exponent below \(1/4\) in his method. His equation (7) and Lemma 2, equation (13), give \(K(r)=\sum_{R_n=r}1/n=1/\varphi(m)\). Indeed the integers with that ratio have radical \(m\), and the geometric product is \(\prod_{p\mid m}1/(p-1)\). A ratio produced by any \(n\le H^{1/8}\) is produced by \(m=\operatorname{rad}(n)\le H^{1/8}\). Thus (2) gives \(O(H^{-7/16}\sqrt{\log H})\) on the entire stated family. [Publisher's primary text](https://www.impan.pl/shop/en/publication/transaction/download/product/83896) and [DOI](https://doi.org/10.4064/aa121-4-6).

At \(r=1/2\), the pattern \(C_2\) is \(B_2=1\). Consequently \(F(1/2)-F((1-\varepsilon)/2)-[1-F(1-\varepsilon)]\) is exactly the joint probability of the left interval and \(B_2=0\). The full right mass at \(1/2\) is likewise entirely odd. Each is \(O(\sqrt{\varepsilon K_H})\); the law conditioned on odd support has twice these joint masses. This does not determine their first-order behaviour at scale \(\varepsilon\).