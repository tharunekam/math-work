# Sharpness of the centered replacement count at cubic density one

For a triple of distinct labels \(a<b<c\), call a signed site available if it belongs to the integer interval and replacing at least one of these three labels by the site strictly decreases the sum of squared distances to the chosen center. Availability here counts the geometric moves tested by the terminal-set argument. It makes no assumption about whether the replacement preserves \(B_3\).

There are integer \(B_3\) sets \(A_j\subseteq[1,N_j]\), with \(m_j=|A_j|\to\infty\) and \(m_j^3/N_j\to1\), for which the number of available signed sites is

\[
 (3/2+o(1))\binom{m_j}{3}
\]

uniformly over all real choices of the center. Every triple supplies its middle-negative site, leaving \((1/2+o(1))\binom{m_j}{3}\) extra sites. This includes either quarter-unit displacement of the interval midpoint. These examples concern the geometric count on actual \(B_3\) sets. They give no assertion that the sets minimize the potential among extremizers.

## Exact interval and cost tests

Normalize integer labels by \(x\mapsto(x-1)/(N-1)\), sending both interval endpoints to \(0,1\). Apply the same map to the real center, denoted below by \(t\). Signed sites transform equivariantly because their coefficients sum to one. Each site comes from an integer, so membership in this closed real interval is exactly the original integer interval requirement.

* The middle-negative site \(a+c-b\) lies strictly between \(a\) and \(c\). Its squared distance to \(t\) is strictly smaller than the larger of those of \(a,c\).
* The right-hand site \(d=b+c-a>c\) is available exactly when \(d\le1\) and \(b+c<2t\). Indeed for each old label \(u\in\{a,b,c\}\) the cost change is \((d-u)(d+u-2t)\). This can be negative for some \(u\) exactly when it is negative for \(u=a\).
* The left-hand site \(z=a+b-c<a\) is available exactly when \(z\ge0\) and \(a+b>2t\). The same calculation chooses \(u=c\).

The two outer strict inequalities cannot both hold. Centers outside \([0,1]\) may be clipped to its endpoints without affecting these tests on distinct triples. No prospective site is already in \(A\), since that would give two different two-term multisets of the same sum. Different choices of the positive pair and negative label give different sites by \(B_3\): equality of two such signed sums is an equality of triple sums, and the negative label in either representation is absent from its own positive pair. Thus the site count really is the sum of the three tests with one count per available signed site, including when more than one deletion could reduce the cost.

## Pairing the outer moves for uniform labels

Sort three independent uniform samples from \([0,1]\), so \((a,b,c)\) has density six on the ordered simplex. On the region \(D=\{a<b<c,\ d=b+c-a\le1\}\), the linear map

\[
 (a,b,c)\longmapsto(b,c,d)
\]

is a bijection onto the ordered triples with their left-hand site in \([0,1]\), up to boundary sets. Its inverse takes \((b,c,d)\) to \((b+c-d,b,c)\), and its Jacobian has absolute value one. For the input triple the right-hand cost test is \(b+c<2t\). For the output triple the left-hand cost test is \(b+c>2t\). Away from a plane of volume zero exactly one of these conditions holds. The expected total number of available outer sites therefore equals the probability of \(D\), independently of \(t\).

By reflecting the samples in \(1/2\), this probability equals \(\Pr(a+b\ge c)\). The latter is

\[
 6\int_0^1\int_{c/2}^{c}(2b-c)\,db\,dc=\frac12.
\]

In particular the pairing counts only candidate sites actually in the interval. A favorable cost comparison on its own would give an incorrect region at a shifted center.

## Integer sets realizing the uniform law

Bose and Chowla give a modular \(B_3\) set \(E_q\subseteq\mathbb Z/M\mathbb Z\) of size \(m=q\) for every prime power \(q\), with \(M=q^3-1\). This is the repeated-summand version of additive uniqueness. Theorem 1 of Nathanson states and proves this version. [Bose and Chowla, 1962](https://doi.org/10.1007/BF02566968) · [Nathanson, *Journal of Number Theory* 238, Theorem 1](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-198.pdf#page=4)

Write \(S(k)=\sum_{x\in E_q}\exp(2\pi ikx/M)\). For a uniformly random unit \(u\) modulo \(M\) and positive integer \(h\), each residue has at most \(\gcd(h,M)\le h\) preimages under \(u\mapsto hu\). Finite Parseval gives \(\sum_{k\bmod M}|S(k)|^2=Mm\), so

\[
 \mathbb E_u |S(hu)/m|^2\le \frac{hM}{m\varphi(M)}.
\]

If \(M\) has \(r\) distinct prime factors, its \(j\)-th smallest is at least \(j+1\); hence \(M/\varphi(M)\le\prod_{j=1}^{r}(j+1)/j=r+1\le1+\log_2M\). Sum the bound for \(1\le h\le\lfloor m^{1/4}\rfloor\). The result tends to zero, so units \(u_q\) can be chosen making that sum tend to zero. The normalized residues of \(u_qE_q\) then converge in distribution to the uniform measure on the circle by the Fourier criterion. Their representatives in \([0,1)\) also converge on the interval, since the circle cut has limiting measure zero.

Take the integer representatives \(r\in\{0,\ldots,M-1\}\) and use labels \(r+1\in[1,M]\). Modular uniqueness under the unit dilation implies integer uniqueness after this common translation. The normalized interval labels \(r/(M-1)\) differ uniformly from \(r/M\) by \(O(1/M)\). Thus their empirical laws converge to the required uniform law, and \(m^3/M\to1\).

Sampling three distinct labels differs from independent sampling with replacement with probability at most \(3/m\). Sorting and using product-measure convergence gives convergence of the three exact geometric tests at any fixed center, since all boundary planes have zero uniform volume. To see uniformity over centers, clip to \([0,1]\) and take a convergent subsequence from any proposed sequence of violating centers. The moving cost thresholds can disagree with the limiting tests only in strips shrinking onto the planes \(a+b=2t\) and \(b+c=2t\). Such strips have limiting probability zero by first bounding their widths by a fixed \(\epsilon\) and then decreasing \(\epsilon\) to zero. The interval-membership boundaries are fixed and also null. This proves the claim for arbitrary choices of centers, including choices made after inspecting the labels.
