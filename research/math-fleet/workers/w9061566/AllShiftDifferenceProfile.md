# A strict variance defect from the integrality of summand differences

Suppose \(A\subseteq\mathbb N_0\) is a cofinite additive basis of order two with ordered counts \(R\) of finite eventual cap \(M\). Write \(F(z)=\sum_{a\in A}z^a\), \(u=1-1/T\), \(r=\sqrt u\), and give \(n\ge0\) probability \(u^n/T\). Set \(\mu=\mathbb E R=F(u)^2/T\), \(V=\operatorname{Var}R\). Then for some \(\eta_M>0\) depending only on \(M\),
\[
\liminf_{T\to\infty} V/\mu\ \ge\ 1+\eta_M.
\]
When \(M\le7\) one can take \(\eta_7=e^{-21}/(1600\sqrt{294})\). The strictness uses integer counts of pairs with specified differences. The bound is small and leaves a nonempty interval of admissible means for cap seven.

## An explicit reference sequence on all positive shifts

For \(h\ge1\), set
\[
D_h(u)=\sum_{a\in A,\,a+h\in A}u^a,\qquad
b_h(u)=\mu\sum_{j\ge0}c_jc_{j+h}u^j,\qquad c_j=4^{-j}\binom{2j}{j}.
\]
The all-shift bound is
\[
\frac{2}{F(u)^2}\sum_{h\ge1}u^h(D_h(u)-b_h(u))^2
\le V/\mu-1+o(1).
\tag{1}
\]
Indeed, on the circle put
\[
L(\theta)=\bigl(|F(re^{i\theta})|^2-\mu/|1-re^{i\theta}|\bigr)/F(u).
\]
The reverse triangle inequality gives \(L^2\le |F(re^{i\theta})^2-\mu/(1-re^{i\theta})|^2/F(u)^2\) pointwise. The circle integral of the latter is \(V/\mu\) by Parseval. The integral of \(L\) is \(1-o(1)\) since \(\int |F(re^{i\theta})|^2=F(u)\), the geometric kernel has circle \(L^1\) norm \(O(1+\log T)\), \(\mu\) is bounded, and \(F(u)\gg\sqrt T\) by coverage. All integrals use Haar probability measure. The binomial expansion of \((1-z)^{-1/2}\) gives \(\widehat L(h)=r^h(D_h-b_h)/F(u)\); this Fourier coefficient is real and even in the frequency. Parseval for \(L\) proves (1).

For every \(h\ge1\),
\[
0\le b_h(u)\le\mu\sqrt{T/(\pi h)}.
\tag{2}
\]
In fact \(\sum c_j u^j=\sqrt T\) and \(c_{j+h}\le1/\sqrt{\pi h}\). The latter follows from \(c_n=(2/\pi)\int_0^{\pi/2}\cos^{2n}x\,dx\) and \(\cos x\le e^{-x^2/2}\).

## Counting pairs in separated intervals

Write \(A(x)=|A\cap[0,x]|\). Direct counting gives
\[
(1-o(1))\sqrt{x}\le A(x)\le(\sqrt{2M}+o(1))\sqrt{x}.
\tag{3}
\]
For the lower estimate all but finitely many targets up to \(x\) are represented by pairs from \(A\cap[0,x]\). For the upper estimate count all such pairs by their sums up to \(2x\).

For cap seven, previous scalar estimates, also recalled below, give \(\mu\le4+o(1)\). Count ordered pairs \((a,b)\in A^2\) with \(a\le T/16\) and \(10T<b\le21T\). Their gap \(h=b-a\) lies between \(9T\) and \(21T\), and \(u^a\ge0.9\) for large \(T\). By (2), \(b_h\le(4+o(1))/(3\sqrt\pi)<0.8\). If \(k_h\ge1\) such pairs have difference \(h\), then \(D_h-b_h\ge0.9k_h-0.8\ge0.1k_h\). Hence \((D_h-b_h)^2\ge0.01 k_h\); the same squared inequality holds for \(k_h=0\).

By (3) the first interval contains at least \((1/4-o(1))\sqrt T\) elements. Every target in \((20T,21T]\) requires at least one summand in the second interval. There are at most \(2A(21T)|A\cap(10T,21T]|\) ordered pairs touching it. Since \(A(21T)\le(\sqrt{294}+o(1))\sqrt T\), the second interval contains at least \((1/(2\sqrt{294})-o(1))\sqrt T\) elements. Thus \(\sum_h k_h\ge(1/(8\sqrt{294})-o(1))T\). Using \(u^h\ge e^{-21}-o(1)\), \(F(u)^2\le(4+o(1))T\) in (1) proves the stated \(\eta_7\).

For a general finite cap choose a fixed integer \(L\ge10\) large enough that \((M+1)/\sqrt{\pi(L-1)}<0.8\). Replace the second interval by \((LT,(2L+1)T]\) and count targets in \((2LT,(2L+1)T]\). The proof above works with \(b_h<0.8\), since \(h\ge(L-1)T\), and yields for example
\[
\eta_M=\frac{e^{-(2L+1)}}{400(M+1)\sqrt{2M(2L+1)}} .
\]
The finite exceptional values of \(R\) contribute \(o(1)\) to \(\mu\), so \(F(u)^2\le(M+1)T\) at large scales.

## Consequence for the cap-seven mean

The geometric mass of the diagonal targets \(2A\) is \(F(u^2)/T=O(T^{-1/2})\). Almost all mass is thus on the levels 2, 4, 6. If \(p=\mathbb P_u(R=4)\), direct expansion gives
\[
V=(6-\mu)(\mu-2)-4p+o(1).
\]
Equation (1) first gives \(V\ge\mu-o(1)\), and hence \(3-o(1)\le\mu\le4+o(1)\) as used above. The strict defect improves the resulting cap-seven inequality to
\[
4p+(\mu-7/2)^2+\eta_7\mu\le1/4+o(1).
\]
In particular every limit point of the Abel mean lies strictly between three and four. This gives a condition on a hypothetical bounded basis. The argument does not settle whether such a basis exists.
