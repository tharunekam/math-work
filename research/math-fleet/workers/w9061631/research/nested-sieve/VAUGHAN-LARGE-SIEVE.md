# Square-root and sub-square-root first denominators

For all but $O(X/\log X)$ integers $n\le X$, there exist $\gg\log n$ ordered, pairwise denominator-disjoint representations $5/n=1/x_i+1/y_i+1/z_i$ with
$$
  0<5x_i-n\ll\sqrt n .
$$
For fixed $0<a<1/2$ one can improve the first-denominator offset to $O_a(\sqrt n/(\log n)^a)$ while retaining $\gg_a(\log n)^{1-2a}$ pairwise disjoint triples and $O_a(X/(\log X)^{1-2a})$ exceptional integers. Every first denominator supplies its explicit first-disjunct weighted divisors.

## Terminal prime interval and one-sided slopes

Work on $N/2<n\le N$; take a parameter $Q$ of order $\sqrt N(\log N)^a$ with $0\le a<1/2$. Use primes $Q/2<q\le Q$ and reduced slopes $1\le s\le r\le S=\lfloor Q^{1/16}\rfloor$ satisfying $5rs\mid q+1$. These mark distinct residues for each fixed $q$. Restricting to $s\le r$ keeps at least half of the coprime-pair harmonic mass by symmetry. The weighted Bombieri–Vinogradov estimate in [VAUGHAN-WEIGHTED.md](VAUGHAN-WEIGHTED.md), applied on this dyadic prime interval and summed by parts, gives
$$
 \sum_{Q/2<q\le Q} \frac{|B_q|}{q}
 =\log\!\left(\frac{\log Q}{\log(Q/2)}\right)
   \sum_{s\le r\le S,\,(r,s)=1}\frac1{\varphi(5rs)}+O_A((\log Q)^{-A})
 \gg\log Q.
$$
Choose whole primes so their total mass is $\lambda=c\log Q+O(1)$ for a sufficiently small absolute $c>0$. For every hit with $q\mid rn+s$, set $t=(q+1)/(5rs)$, $k=(rn+s)/q$, $x=stk$, $y=n(q+1)/5$ and $z=nrtk$ as before. The restriction $s/r\le1$ gives
$$
 \frac n q < 5x-n = \frac n q +(1+1/q)\frac sr < \frac n q+2 .
$$

## Additive large sieve for the hit count

Put $w_q=|B_q|/q$ and $H(n)=\sum {\bf1}_{n\bmod q\in B_q}$. Normalize the discrete Fourier coefficients $c_{q,h}=q^{-1}\sum_{u\in B_q}\exp(-2\pi ihu/q)$. Then
$$
 H(n)-\lambda=\sum_q\sum_{h=1}^{q-1}c_{q,h}\exp(2\pi ihn/q),\qquad
 \sum_{h=1}^{q-1}|c_{q,h}|^2=w_q(1-w_q).
$$
Since all $q$ are different primes, the frequencies $h/q$ are reduced and distinct modulo 1, with spacing at least $Q^{-2}$. The dual form of the additive large sieve therefore gives
$$
  \sum_{N/2<n\le N}|H(n)-\lambda|^2
     \le (\lceil N/2\rceil+Q^2)\sum_q w_q(1-w_q)
     \ll (N+Q^2)\lambda .
$$
Hence $H(n)\ge\lambda/2$ except at $O((N+Q^2)/\lambda)$ integers in the dyadic interval. The precise inequality follows by taking the adjoint of the finite Fourier matrix in Montgomery and Vaughan's Theorem 1. [Montgomery and Vaughan, *The large sieve*, Mathematika 20 (1973)](https://doi.org/10.1112/S0025579300004708)

For $a=0$ use $Q=\sqrt N/3$. If $q<Q'\le Q$, then $n/q-n/Q'\ge n/Q^2>2$ on this interval. Thus all first denominators differ. The middle denominators distinguish their moduli. The last denominators have normalized values $(r/s+1/n)(1+1/q)$. Distinct slopes differ by at least $1/S^2$, and perturbation from $1/q$ is $O(S/Q)=o(1/S^2)$. Within a fixed slope the factor is strictly monotone. Also $x<n<y$ and all $z\ge n^2/(5S)$ exceed all $y$. This gives the claimed $\log n$ representations.

For $a>0$, different primes may give the same integer $d=5x-n$. For fixed $d$, the values $n/q$ belong to an interval of length two. For two such primes $q<Q'$, their difference is less than $2Q^2/n$. Hence a given first denominator occurs at most $1+\lceil2Q^2/n\rceil=O((\log N)^{2a})$ times. Keep one modulus for each distinct $x$. The middle and last denominator disjointness argument is unaffected since $Q=N^{1/2+o(1)}$. Together with the large sieve bound and dyadic summation this proves the statement.

## Arbitrarily slow loss for almost all primes

For every nondecreasing $g(n)\to\infty$, a density-one subset of the primes has pairwise disjoint triples with $5x-n\ll\sqrt n\,g(n)$. In each dyadic interval use $Q=\sqrt N/3$ and $Q/G<q\le Q$, where $G=\min(\max(2,g(N/2)),\exp(\sqrt{\log N}))$. The harmonic prime-interval factor is $\asymp(\log G)/\log N$, so choose $\lambda\asymp(\log N)\log G$. The same exact large-sieve bound leaves $O(N/(\log N\log G))$ exceptional integers and gives $\gg(\log N)\log G$ hits to every other input. The separation condition $(S+1)S^2<Q/G$ is uniform. By dyadic summation the exceptional count is $o(X/\log X)$ as $g(n)\to\infty$. The same conclusion holds for primes in each fixed reduced arithmetic progression by its prime number theorem.

The sub-square-root bound has a moving version for almost all integers. On each dyadic interval choose $1\ll G\ll\sqrt{\log N}$ and $Q=\sqrt{N\log N}/G$. One gets $\gg G^2$ disjoint triples outside $O(N/G^2)$ exceptions with $5x-n\ll \sqrt{n/\log n}\,G$. All these distribution statements are analytical results. The finite arithmetic identities, order and separation appearing in them have companion Lean formalizations.