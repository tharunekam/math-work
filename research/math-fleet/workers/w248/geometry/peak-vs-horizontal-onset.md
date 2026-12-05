# Where a largest sphere must lie compared with the first horizontal edge

Write $P(n)$ for any radius maximizing the registered sphere size in $\mathrm{SL}_2(\mathbb Z/n\mathbb Z)$. Put $\varphi=(1+\sqrt5)/2$ and $\alpha=((3+\sqrt{13})/2)^{1/4}$. Uniformly in $n\ge3$,

$$
P(n)\ \ge\ \frac{3\log n-\log\log n-O(1)}{\log\varphi}.
$$

The $O(1)$ is an absolute constant for the four fixed registered generators. Along the odd moduli $N_m$ constructed in the sharp-onset theorem, the first horizontal translation edge has radius $h(N_m)$ with $h(N_m)/\log N_m\longrightarrow1/\log\alpha$. Consequently

$$
\liminf_{m\to\infty}
\frac{P(N_m)-h(N_m)}{\log N_m}
\ \ge\ \frac3{\log\varphi}-\frac1{\log\alpha}>0.
$$

This controls each choice of maximizing radius, including ties.

## Proof

For the registered generators, the Cayley graphs of the full congruence groups form a family of bounded-degree expanders by Corollary 2.13 of Lubotzky's survey. Their diameters are therefore $O(\log n)$. For completeness, a ball of size at most half the graph grows by a fixed factor at every step, by the vertex-expansion inequality. A ball of radius $C\log |G_n|$ consequently contains more than half the vertices. Two such balls about arbitrary roots meet, giving diameter at most $2C\log|G_n|$. The exact group order satisfies $n^3/2<|G_n|\le n^3$. There are therefore at most $C'\log n$ nonempty spheres, and at least one has cardinality at least $c\,n^3/\log n$. [Lubotzky, *Expander graphs in pure and applied mathematics*, Corollary 2.13](https://www.cs.princeton.edu/~zdvir/expanders/lubotzky%20survey.pdf#page=13)

In the infinite projective modular group the sphere sizes start $1,3,6,10$ and follow the Fibonacci recurrence from radius four. Induction gives $h_d\le4\varphi^d$; summing the geometric series and allowing two signed matrix lifts bounds every finite full-group ball by $C''\varphi^d$. A largest sphere of radius $P$ lies in that ball, giving $c\,n^3/\log n\le C''\varphi^P$. Taking logarithms proves the uniform bound. The sharp horizontal-edge limit along $N_m$ yields the displayed difference. [Integral sphere calculation](https://github.com/tharunekam/math-work/blob/277cef904c4ba684cc930a297acf6683f4d8746f/research/math-fleet/workers/w03/runs/20261203T1025Z-mo515077/theory/STRUCTURE.md) · [Proof of the sharp horizontal-onset limit](https://github.com/tharunekam/math-work/blob/2ff05f96d4ae90078364153d9d6e69f0e063c702/research/math-fleet/workers/w248/odd-girth/sharp-onset.md)

The same comparison sharpens the gap for the distinct, mixed-scalar $U_k$ family. Since $n_k=3U_k$ and $U_k=(\rho^k-\rho^{-k})/(\rho-\rho^{-1})$ for $\rho=\alpha^8$, one has

$$
P(n_k)-8k\ \ge\
\left(\frac{24\log\alpha}{\log\varphi}-8\right)k
-\frac{\log k}{\log\varphi}-O(1).
$$

Here $8k$ is the exact radius of the distinguished central strict local maximum. A separate elementary argument gives the explicit finite bound $P(n_k)\ge9k+1$ at every $k\ge36$. [The finite quantitative estimate](https://github.com/tharunekam/math-work/blob/7c2ef42154fdcf8af101e644fcdc0d64aee545b8/research/math-fleet/workers/w248/geometry/global-peak-separation.md)
