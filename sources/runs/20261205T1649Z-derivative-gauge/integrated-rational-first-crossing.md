# Integrated first crossings and variable prime support at a rational centre

Let \(x=a/b\in(0,1)\) be reduced and unattained by squarefree Euler ratios (in particular \(3/4\) or \(5/8\)). Fix \(0<t<1\), write \(P=H^t\), and choose one sign. For a squarefree \(m\), let \(e_m=b\varphi(m)-am,\ p_m=P^+(m)\) (with \(p_1=1\)). Put \(V(P)=\prod_{p\le P}(1-1/p)\). With \(D_P=\prod_{p\le P}p^{B_p}\) for independent Bernoulli means \(1/p\), write
\[
 F_t^\pm(H)=\Pr(0<\pm(\varphi(D_P)/D_P-x)\le 1/H).
\]
Exact rational comparison and the prefix atom formula give for \(1<H_0<X\)
\[
 \int_{H_0}^X\frac{F_t^\pm(H)}{V(H^t)}\,dH =
 \sum_{\substack{m\ {\rm squarefree}\\ \pm e_m>0}}
 \frac{\left[\min(X,bm/|e_m|)
                  -\max(H_0,p_m^{1/t})\right]_+}{\varphi(m)}. \tag{1}
\]
Each term occurs precisely while \(p_m^{1/t}\le H\le bm/|e_m|\); only finitely many terms are nonzero. On a lower hit the last active prime crosses \(x\) for the first time when \(H\) is large, since deleting it raises the ratio by \(\gg H^{-t}\), greater than the window width.

Under a finite positive ordinary derivative at \(x\), the all-positive-power prefix tangent theorem gives \(F_t^\pm(H)\asymp_{x,t} H^{-1}\) for all sufficiently large \(H\). Since \(V(H^t)^{-1}\sim e^\gamma t\log H\), the sum in (1) is then \(\asymp_{x,t}(\log X)^2\) for each fixed \(t\). For \(t>30/43\), the exact prefix transfer \(F_t^\pm(H)\sim L/H\) improves the equivalent to \(L e^\gamma t(\log X)^2/2\).

This yields a fixed-sum criterion: as \(X\to\infty\), for either sign,
\[
 \sum_{\substack{p_m\le X^t,\;0<\pm e_m\le bm/p_m^{1/t}\\
                   m\ {\rm squarefree},\; |e_m|\le bm/H_0}}
       \frac1{|e_m|}\ \gg_{x,t}(\log X)^2. \tag{2}
\]
Take \(H_0>2/x\) fixed so \(\varphi(m)\ge xm/2\) on these terms; (2) follows by majorizing the length in (1) by \(bm/|e_m|\). A subquadratic upper bound on (2) along a sequence would exclude the derivative. No such bound is proved here.

There is also a necessary condition for the variation of the prime support *across* local hits. Let \(q_p\) denote the conditional probability \(p\mid D_P\) given the signed hit at \(H\). Then
\[
  2\sum_{p\le P}q_p(1-q_p)\log p\ \ge\ (1-o(1))\log H. \tag{3}
\]
Indeed, any hit satisfies \(m\gg H\), and its conditional probability is \(O(1/\log H)\) by the finite positive tangent lower bound and the exact mass \(V(P)/\varphi(m)\). Two independent conditional samples \(S,T\) thus differ with probability \(1-o(1)\). For distinct samples the quotient of their Euler ratios differs from 1 by \(O(1/H)\) and has a denominator at most \(\prod_{p\in S\triangle T}p\), by cancelling the common primes. It cannot equal 1 by inspection of the largest remaining prime. The mean of \(\sum_{p\in S\triangle T}\log p\) is the left side of (3). For the unrestricted Bernoulli law the same expression is \((2t+o(1))\log H\). Thus at \(t<1/2\) the conditioning would have to increase coordinate disagreement by a positive fraction of \(\log H\). A deterministic common block of small primes cancels from this comparison; log-denominator growth from such a block alone cannot account for (3).
