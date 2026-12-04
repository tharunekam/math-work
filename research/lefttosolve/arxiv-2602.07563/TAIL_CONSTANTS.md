# Exact leading tail constants at the first physical pole

The [all-board complementary atom](ALL_BOARD_COMPLEMENT.md) determines the leading pole of the actual normalized cost $Y=(mn/k)C$. Write $M(u)=\mathbb E e^{uY}$. For $q>k$ define $G(q)=\prod_{i=1}^{k-1}(q-i)/(q-k)^{k-1}$, meaning $G(q)=(q-1)_{k-1}/(q-k)^{k-1}$, where $(x)_j$ is a falling factorial. Let $s$ be the nonsaturated dimension when there is exactly one.

| Dimensions | Pole order $L$ at $u=1$ | $\Gamma=\lim_{u\uparrow1}(1-u)^L M(u)$ |
|---|---:|---|
| $m,n>k$ | $1$ | $\dfrac{k^{k-1}}{(k-1)!}\,G(m)G(n)$ |
| Exactly one of $m,n$ equals $k$ | $k$ | $G(s)$ |
| $m=n=k$ | $2k-1$ | $k!/k^k$ |

In fact the two upper reference chains are the only natural factors with unit scale. For $q>k$ their nonunit part, evaluated at $u=1$, is
$$
 \prod_{i=1}^{k-1}\left(1-\frac{qi}{k(q-k+i)}\right)^{-1}
 =\frac{k^{k-1}}{(k-1)!}G(q).
$$
For $q=k$ all its scales are one. Multiply the appropriate nonunit factors by the common complementary atom $k!/k^k$ and count the unit scales, taking the shared corner once. The resulting coefficient is positive, so no leading pole cancels.

Consequently for fixed feasible dimensions and $y\to\infty$,
$$
 \Pr(Y>y)\sim\frac{\Gamma}{(L-1)!}y^{L-1}e^{-y}.
$$
The density has the same leading asymptotic. Indeed the positive-rate finite holding-path representation has a rational transform; all other remaining real poles have normalized location strictly greater than one. Each partial-fraction term at a pole $b$ gives an exponential $e^{-by}$ times a polynomial, and the inverse transform of $\Gamma/(1-u)^L$ is exactly $\Gamma y^{L-1}e^{-y}/(L-1)!$. No continuation of the defining expectation through the pole is required. These are fixed-board tail asymptotics; no uniformity of the remainder in growing dimensions is asserted.
