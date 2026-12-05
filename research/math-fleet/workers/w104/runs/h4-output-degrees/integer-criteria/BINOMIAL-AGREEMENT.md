# A binomial parity refinement of the Frobenius agreement bound

Let $2^m-1=hr$ and suppose $d\equiv2^j\bmod h$. For $0\le k<r$ define the integers
$$U_k=1+\frac{h\sum_{0\le a\le hk,\ h\mid a}\binom{hk}{a}-2^{hk}}{2}.$$
Form $P(T)=\sum_{k<r}(U_k\bmod2)T^k$ over the binary field, and put
$$w=r-\deg\gcd(T^r+1,P(T)).$$
If the differential uniformity of $x^d$ is at most four in a field containing $\mathbb F_{2^m}$, then
$$h+1+2w\le4r.$$
The original W23 single-subgroup agreement bound is $h+1\le4r$. The term $2w$ measures capacity unavailable in the cosets whose number of distinguished pairs is odd.

## Proof

For $t\in\mu_h\setminus\{1\}$ let $x=t/(1+t)$. The derivative value at $x$ equals $(1+t)^{2^j-d}$, hence depends only on $c=(1+t)^h\in\mu_r$. Inverting $t$ translates $x$ by one, and leaves $c$ unchanged. For each $c\in\mu_r$ let $\eta_c$ be the number of these inverse pairs of ratios with that value of $c$. Add one to $\eta_1$ for the additional input pair $0,1$, whose derivative is one. Then $\sum_c\eta_c=(h+1)/2$. Every pair counted by the same $c$ has the same derivative output, including the additional pair at $c=1$. Under a four-fibre bound, each $\eta_c$ is at most two, and an odd $\eta_c$ is at most one.

For a complex primitive $h$th root $\zeta$, sum $(1+\zeta^i)^{hk}$ over $0\le i<h$. The binomial expansion gives $h\sum_{h\mid a}\binom{hk}{a}$. The identity root contributes $2^{hk}$ and every other inverse pair contributes twice the same value, since $\zeta^{ihk}=1$. The sum over one representative from every inverse pair is therefore the ordinary integer $U_k-1$. To transfer this integer identity, regard the representative sum as a polynomial in $\zeta$ with integer coefficients. Its difference from $U_k-1$ is divisible by the monic cyclotomic polynomial $\Phi_h$. Every primitive $h$th root in characteristic two satisfies the reduction of $\Phi_h$, since $h$ is odd and $T^h-1$ is squarefree. Adding the extra pair at $c=1$ gives $U_k\bmod2=\sum_c(\eta_c\bmod2)c^k$.

For fixed $b\in\mu_r$, geometric summation now gives $P(b^{-1})=\eta_b\bmod2$: the other roots contribute zero, and $r$ is odd. Since $T^r+1$ is squarefree, $w$ counts exactly the $b$ for which $\eta_b$ is odd. Consequently $(h+1)/2\le2r-w$, as asserted.

| $m$ | $h$ | $r$ | $w$ | $h+1+2w$ | $4r$ |
|---:|---:|---:|---:|---:|---:|
| 11 | 89 | 23 | 23 | 136 | 92 |
| 12 | 117 | 35 | 15 | 148 | 140 |

Both rows give all-extension obstructions using only binomial residues and a binary polynomial gcd. The explicit equal-sum witnesses in the adjacent subgroup certificate give the stronger fibre lower bound ten in the second row. The program computes binomial sums modulo four by multiplying the factors $(1+X)^{2^i}$ in $(\mathbb Z/4)[X]/(X^h-1)$ and independently checks the modular routine against direct binomial sums in 1,275 small cases.
