# Many genuinely different prime representations in every sufficiently long interval

Fix real numbers $0 \leq \eta < \delta \leq 1$. For each parity there are constants $c>0$ and $X_0$, depending only on the exponents, with the following property. For every $X\ge X_0$ and $X^{0.525}\le H\le X$, at least $cH$ integers $n$ of the specified parity in $(X,X+H]$ have at least $c\log n$ admissible representations
$$
n=p+F_s+F_t^2,\qquad n^\eta\le n-p\le n^\delta,\qquad s,t\ge c\log n .
$$
Across the chosen representations the primes are pairwise distinct, the linear indices are pairwise distinct, and the squared indices are pairwise distinct. Both indices exceed one and at least one Fibonacci term is odd. The threshold and constants are uniform over the location and length of the interval. The conclusion guarantees a positive fraction in each interval. Sun's pointwise conjecture for every integer at least five remains open.

## An injective rectangle of shifts

Write $L=\log X$. Choose positive exponents $v_1<v_2<u_1<u_2<\delta$ with $u_1>\eta$. Use the indices satisfying
$$
 X^{u_1}<F_s<X^{u_2},\qquad X^{v_1}<F_t^2<X^{v_2}.
$$
Require $F_s$ to be odd. Require $F_t$ to be even when the input parity is even and odd when the input parity is odd. Each index set has size comparable to $L$, since Fibonacci numbers grow geometrically and the parity pattern has period three. Consecutive linear values in the rectangle have gap at least a constant times $X^{u_1}$, which exceeds the entire variation in the squared coordinate. All shifts $d_{s,t}=F_s+F_t^2$ are consequently distinct. They are $o(X)$ and satisfy the two displayed deficit bounds uniformly for $X<n\le2X$ once $X$ is large.

## A first moment independent of the interval location

For every shift, put $y=X-d_{s,t}\sim X$. The last page of Baker, Harman and Pintz gives a lower bound of order $y^{0.525}/\log y$ for the number of primes in the forward interval $(y,y+y^{0.525}]$. This interval fits inside $(y,y+H]$ even at the lower endpoint $H=X^{0.525}$, since $y<X$. If $H\le 2(2X)^{0.525}$, this first block already covers a constant fraction of the length. Otherwise concatenate forward blocks from each previous right endpoint until the next block no longer fits. The remainder has length at most $(2X)^{0.525}$, so the covered blocks have total length at least $H/2$. In both cases the number of eligible odd primes is at least a constant times $H/L$, uniformly in the shift. [Baker, Harman and Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

For each integer $n$ of the whole interval, put an edge between $s$ and $t$ if $n-d_{s,t}$ is prime. Every edge automatically has the specified input parity. If $E_n$ counts the edges, sum over the rectangle to obtain $\sum_n E_n\gg HL$.

## Bounding the sum of squared degrees

For two distinct shifts $d,d'$ in the rectangle put $h=|d-d'|>0$. For a shared row or column, $h$ is even. Both residuals are comparable to $X$, so they exceed any sieving prime below $H^{1/20}$. The dimension-two upper-bound sieve, applied to integers in any interval of length $H$, gives
$$
 \#\{n:n-d, n-d'\text{ prime}\}
 \ll \frac{H}{(\log H)^2}
 \prod_{\substack{\ell>2\\ \ell\mid h}}\frac{\ell-1}{\ell-2}.
$$
The constant is uniform in both intercepts. Away from the primes dividing $h$, the two linear forms remove two residues per prime. At primes dividing $h$ they remove one. For each squarefree modulus $m$, the discrepancy from the main residue count is at most $2^{\omega(m)}$. The dimension bound is uniformly at most two. For example, taking sieve level $H^{1/2}$ and sieving primes below $H^{1/20}$ makes the summed remainder $O(H^{1/2}(\log H)^C)$. The Euler product gives the displayed factors. The one-form bound used for the diagonal is $O(H/\log H)$. Here $\log H\asymp L$. [Selberg sieve and the interval formulation](https://web.math.princeton.edu/~gyujino/Selbergsieve.pdf)

For $e=1,2$, the sum of the displayed arithmetic factor over $i\ne j\$ between 2 and $CL$, with $h=|F_i^e-F_j^e|$, is $O_C(L^2)$. The proof in section 5 of the linked note handles both powers. It bounds preimages per Fibonacci period and sums over squarefree divisors using the largest period of a prime divisor. The finitely many small primes contribute an absolute factor. The ratio between the factors $(\ell-1)/(\ell-2)$ and $1+1/\ell$ has convergent product over odd primes. [Full two-power singular-series proof](../index-obstructions/ARBITRARY-DEEP-INDICES.md) · [Lee's Fibonacci estimate](https://arxiv.org/abs/1011.0173)

Fix one squared index and sum the square of its vertex degree over $n$. The diagonal contributes $O(LH/\log H)=O(H)$ and the off-diagonal contributes $O(HL^2/(\log H)^2)=O(H)$, using $e=1$. A fixed linear index obeys the same bound by $e=2$. If $B_n$ is the sum of the squared degrees of all vertices in both parts, then $\sum_n B_n\ll HL$.

## Extracting disjoint witnesses

Let $V_n$ be the maximum matching size. The endpoints of a maximal matching form a vertex cover. The sum of the degrees on this cover is at least $E_n$, so Cauchy–Schwarz gives $E_n^2\le 2V_n B_n$. A second Cauchy–Schwarz inequality, now over inputs, yields
$$
 (\textstyle\sum_n E_n)^2\le 2(\sum_n V_n)(\sum_n B_n).
$$
The moment bounds give $\sum_n V_n\gg HL$. Every $V_n\ll L$, so a positive fraction of the integers have $V_n\gg L$. A matching supplies distinct indices in both coordinates. Injectivity of the rectangle supplies distinct primes. All constants are uniform in $X,H$ once the fixed rectangle exponents are chosen.

The accompanying Lean file expresses the final counting implication in finite integer arithmetic with explicit budgets. The short-interval prime theorem and the analytic sieve estimates enter the mathematical proof as published inputs.
