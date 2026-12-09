# Square-root scale of the first denominator for almost all inputs

For each fixed $\varepsilon>0$, all but $O_\varepsilon(X/(\log X)^2)$ integers $n\le X$ have at least $c_\varepsilon(\log n)^2$ ordinary Egyptian fraction representations
$$
 5/n=1/x_i+1/y_i+1/z_i,\qquad x_i<y_i<z_i,\qquad
 0<5x_i-n\le C_\varepsilon n^{1/2+\varepsilon}.
$$
All denominators across the entire selected collection are pairwise distinct. Each first denominator is an explicit witness to the first disjunct of the registered weighted-divisor conclusion. In particular, the relative exceptional proportion among primes is $O_\varepsilon(1/\log X)$. The argument applies without a primality assumption on the input.

## Second moment across a dyadic interval

Work on $N/2<n\le N$, and write $L=\log N$. It is enough to consider $0<e=\min(\varepsilon,1/8)$. Choose
$$
  \delta=\tfrac12-e/4,\qquad b=1-e/2,\qquad
  \alpha=e/20,\qquad Z=N^\delta,\quad S=\lfloor Z^\alpha\rfloor.
$$
Use prime moduli $Z^b<q\le Z$ and reduced slopes $1\le r,s\le S$ with $5rs\mid q+1$. The conditions $2\alpha<b/2$ and $S^2<Z^b$ guarantee that the divisor-weighted Bombieri–Vinogradov proof and exact root counting in [VAUGHAN-WEIGHTED.md](VAUGHAN-WEIGHTED.md) apply. Partial summation changes the factor $\log 2$ in that proof to $\log(1/b)>0$. The available reciprocal mass is at least $c_e(\log Z)^2$. Retain an initial set of whole moduli with reciprocal mass $\lambda$ between $a_e(\log Z)^2$ and $a_e(\log Z)^2+1$, choosing $a_e>0$ sufficiently small. Let $B_q$ denote the set of marked roots modulo $q$, $w_q=|B_q|/q$, and $H(n)=\sum_q{\bf1}_{n\bmod q\in B_q}$.

Under the uniform measure on the dyadic integer interval of length $T$, the mean of each indicator equals $w_q+O(|B_q|/T)$. For $q\ne Q$, CRT gives the mixed second moment $w_qw_Q+O(|B_q||B_Q|/T)$. Expressing $H^2=H+\sum_{q\ne Q}I_q I_Q$ and expanding around the deterministic center $\lambda$ yields
$$
 \mathbb E(H-\lambda)^2
 \le \lambda + O\left(\frac{(\sum_q|B_q|)^2+(1+2\lambda)\sum_q|B_q|}{T}\right).
$$
There are at most $Z$ moduli and $S^2$ roots per modulus. The error is $o(1)$ since $\delta(2+4\alpha)<1$ and $T\asymp N$. Chebyshev bounds the count of $H(n)<\lambda/2$ by $O_e(N/\lambda)$. For every other input, the number of distinct prime hits is $\gg_e(\log N)^2$.

At each hit the explicit construction has $0<5x-n\le n/Z^b+2S\ll_e n^{1/2+e}$ because $\delta b>1/2-e$. The disjointness proof in [VAUGHAN-DISJOINT.md](VAUGHAN-DISJOINT.md) remains valid: $n>2SZ^2$ by $\delta(2+\alpha)<1$, $(S+1)/Z^b<1/S^2$ by $3\alpha<b$, and $n>S(Z+1)$. Summing the dyadic exception bounds gives $O_e(X/(\log X)^2)$ through $X$ (inputs below $\sqrt X$ already fit the bound).

## Subpower loss above the square-root scale

The parameters can move. Put $W=L^\gamma$ for any fixed $1/3<\gamma<1$ and use
$$
   S=\lfloor e^W\rfloor,\qquad
   Z=N^{1/2}e^{-4W},\qquad Y=N^{1/2}e^{-8W},\qquad Y<q\le Z .
$$
The roots stay distinct and the distribution argument at every real truncation point $t\in[Y,Z]$ is uniform: $5S^2$ lies far below $t^{1/2}/(\log t)^B$ for every fixed $B$. The weighted prime-counting error after summation by parts is $O_A(L^{-A})$. The prime harmonic interval has main factor $\log(\log Z/\log Y)\asymp W/L$, so $\sum_q w_q\gg W^3/L$. Choose whole moduli to achieve $\lambda\asymp W^3/L$, which tends to infinity. Since $(ZS^2)^2/N\le e^{-4W}$, the same second moment has variance bounded by $\lambda+o(1)$. Offsets at each hit obey $5x-n\le n/Y+2S\ll\sqrt{n}\exp(C(\log n)^\gamma)$. The separation requirements $n>2SZ^2$, $(S+1)/Y<1/S^2$ and $n>S(Z+1)$ still hold. Thus, apart from $O_\gamma(X/(\log X)^{3\gamma-1})$ integers, one obtains $\gg_\gamma(\log n)^{3\gamma-1}$ pairwise disjoint triples at this near-square-root precision. Taking $\gamma>2/3$ gives density one among primes as well.

## Higher log powers with polynomial closeness

For every fixed $A>0$ there is a fixed $\eta_A>0$ such that all but $O_A(X/(\log X)^A)$ integers have $\gg_A(\log n)^2$ pairwise disjoint triples with $5x-n\ll_A n^{1-\eta_A}$. Take an integer $h\ge\max(1,A/2)$, and set $Z=N^{1/(4h+4)}$, $b=3/4$, $\alpha=1/32$. Again select mass $\lambda\asymp_A(\log N)^2$. For independent Bernoulli variables $J_q$ of means $w_q$, the centered $2h$-moment of their sum is $O_h(\lambda^h)$ for $\lambda\ge1$. Indeed every monomial with a singleton index has zero expectation, leaving at most $h$ distinct indices. At multiplicity at least two each centered absolute moment is at most $2w_q$, and summation over the finitely many index partitions gives the bound.

For the actual indicators, expand the centered moment into products and collapse repeated indicators. Each nonempty subset of moduli contributes its independent expectation plus a CRT endpoint error $O(\prod |B_q|/N)$. Counting the at most $(Z+1)^{2h}$ ordered choices in the expansion, or directly expanding $(\sum I_q-\lambda)^{2h}$, gives total normalized error $O_h((ZS^2+\lambda+1)^{2h}/N)=o(1)$. The probability of $H\le\lambda/2$ is $O_h(\lambda^{-h})$. Taking $\eta_A=b/(4h+4)>0$ and using the same separation inequalities finishes the bound. All estimates in this note are mathematical arguments using the cited prime distribution theorem. The Lean companion files formalize the exact integer witness and spacing identities.