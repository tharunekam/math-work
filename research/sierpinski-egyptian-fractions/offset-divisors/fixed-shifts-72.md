# Seventy-two fixed shifts in the bounded divisor problem

Write $p=278460k+1$. For each divisor $m+1$ of 278460 with $5\mid m+1$, put
\[
 B_m=(m+1)/5,\qquad c_m=278460/(m+1),\qquad n_m=c_m k+1,\qquad x_m=B_m n_m.
\]
There are 72 distinct shifts, the first being 4 and the last 278459. We have $5x_m=p+m$, so all are legitimate bounded choices once $p\ge139230$. This derivation works for all positive $p$ in the progression, without a primality or a nested-divisor hypothesis.

For the unit group $U_m=(\mathbb Z/m\mathbb Z)^\times$, define two sets
\[
 T_m=\{-b/a:a\mid B_m,\ b\mid B_m\},\qquad
 G_m=\{r\in U_m:\langle r\rangle\cap T_m\ne\varnothing\}.
\]
Every divisor of $B_m$ is a unit modulo $m$, since $5B_m=m+1$. A prime $\ell\mid n_m$ with $\ell\bmod m\in T_m$ supplies two positive divisors $a\ell,b\mid x_m$ satisfying $m\mid a\ell+b$. Thus just one marked prime factor solves the literal unweighted alternative in the original bounded-divisor problem.

Any prime factor of $n_m$ in $G_m$ causes strict growth of the divisor-residue set as long as opposite divisors have not been found. Indeed, if after adjoining a factor $\ell$ the set were unchanged, multiplication by $\ell$ would carry every old divisor class back into the old set. It contains the classes of all positive divisors of $B_m$. Hence a power of $\ell$ taking $a$ to $-b$ would put two opposite classes into this same set. An opposite-free set is disjoint from its negation, so has at most $\lfloor m/2\rfloor$ elements, also for even $m$. The initial set already has $\tau(B_m)$ distinct classes. Consequently, failure of every one of our 72 choices implies both of the following pointwise statements for each $m$.

- No prime factor of $n_m$ belongs to $T_m$ modulo $m$.
- At most $\lfloor m/2\rfloor-\tau(B_m)$ prime factors of $n_m$, counted with multiplicity, belong to $G_m$ modulo $m$.

The generic growth implication is the Lean theorem **scaled_opposite_of_factors** in **ScaledResidueGrowth.lean**. The unit-group classification of all 72 offsets and the counting argument in this note are independent integer computations and classical analytic number theory.

## Complete finite arithmetic

The first algorithm enumerates every cyclic subgroup by the orbit of one generator and classifies all of its generators together. It calculates the direct targets by Euclidean modular inversion. The second algorithm generates the multiplicative monoid of exponent maps modulo $\varphi(m)$ and takes reverse graph reachability from the direct targets. It constructs the targets independently from $a^{-1}=5(B_m/a)\bmod m$. Its exponent maps consist of the primes dividing $\varphi(m)$ and generators of the units modulo $\varphi(m)$. Every positive exponent factors into powers of the former and an integer coprime to $\varphi(m)$, proving that these maps suffice. Every unit class is explicitly compared between the two algorithms.

Across all 72 moduli there are 820,126 unit classes and 2,585 cyclic subgroups. The second method used 5,674,252 directed edges. The classification agrees at every class: 5,184 classes give an immediate prime divisor witness and 784,362 cause growth. The sum of the 72 upper bounds on the number of growth factors is $C=457608$.

Define the two sieve dimensions by
\[
 \delta_T=\sum_m |T_m|/\varphi(m)=5.89933702624429\ldots,\qquad
 \delta_G=\sum_m |G_m|/\varphi(m)=58.60550953447075\ldots .
\]
The attached JSON gives the exact rational numbers and the complete per-offset counts. The unweighted sums of class counts alone do not give these densities.

## Quantitative exceptions among all integers and among primes

Let $E(X)$ count $k$ up to $X$ for which none of the 72 choices has a pair of opposite divisor residues. The estimates below are asymptotic with fixed offsets. For each $\epsilon>0$,
\[
 E(X)\ll_\epsilon {X\over(\log X)^{\delta_G-\epsilon}}.
\]
If one also requires $278460k+1$ to be prime, the exponent becomes $1+\delta_G-\epsilon$. In particular the bounds with exponents 58.6 for all integers and 59.6 for primes both hold. Even if only the immediate single-prime witnesses are used, the corresponding exponents are $\delta_T-\epsilon$ and $1+\delta_T-\epsilon$.

Here are details accounting for collisions, exceptions and the truncation of the sieve. For $H_m=T_m$ or $G_m$ and a prime $\ell$, mark an index $m$ when $\ell\bmod m\in H_m$. It excludes or counts the residue $k=-c_m^{-1}\bmod\ell$. Omit the fixed finite set of primes dividing any $m$, $c_m$ or nonzero $c_m-c_{m'}$, and all primes up to 73. For the prime variant also include $c_0=278460$ with every prime marked and omit primes dividing a nonzero $c_0-c_m$. The marked residues are distinct. Let $\nu(\ell)$ be their number, at most 73, and $\nu(d)$ their multiplicative extension to squarefree $d$. Simultaneous matches at distinct primes consist of exactly $\nu(d)$ classes modulo $d$ by the Chinese remainder theorem. The prime-number theorem in the finitely many fixed progressions, or Mertens' second theorem in these progressions, gives
\[
 \sum_{\ell\le z}{\nu(\ell)\over\ell}=\delta\log\log z+O(1),
\]
where $\delta$ is the applicable dimension, including the extra 1 for the prime test.

Put $Y=\log\log X$, let $L$ be the smallest even integer at least $1000Y$, let $z=X^{1/(4L)}$, and let $t=1/Y$. All arguments concern sufficiently large $X$. Let $N_z(k)$ count primes up to $z$ whose marked residue contains $k$. In the growth case, every failure has $N_z(k)\le C$ by the pointwise bounds. In the direct case $C=0$. In the prime variant the additional root contributes nothing for $278460k+1>z$; smaller integers cost $O(z)$.

We bound the count by $t^{-C}\sum_{k\le X}t^{N_z(k)}$. Independently retain a marked prime with probability $1-t$. For each $k$, the probability that no matching prime is retained equals $t^{N_z(k)}$. The even Bonferroni upper bound truncated after $L$ intersections permits replacing each intersection count by $X\nu(d)/d+O(\nu(d))$. All moduli in this sum satisfy $d\le z^L=X^{1/4}$, and $\nu(d)\le73^L=(\log X)^{O(1)}$. Their total error is $O(X^{1/4}(\log X)^{O(1)})$. Thus no distribution estimate for progressions with growing modulus is used here.

Write $S=\sum_{\ell\le z}\nu(\ell)/\ell$. Each elementary symmetric term of degree $j$ is at most $S^j/j!$. Since $S\le74Y$ for sufficiently large $X$, the tail beyond $L$ is at most $2(eS/(L+1))^{L+1}\ll(\log X)^{-100}$. Completing the Euler product therefore bounds the sum by
\[
 X\prod_{\ell\le z}\left(1-(1-t){\nu(\ell)\over\ell}\right)
 +O\left(X(\log X)^{-100}+X^{1/4}(\log X)^{O(1)}\right).
\]
The product is $O((\log z)^{-\delta})$: its logarithm is at most $-(1-t)S$ and $tS=O(1)$. Multiplying by $t^{-C}$ gives
\[
 E(X)\ll {X(\log\log X)^{C+\delta}\over(\log X)^\delta}.
\]
The displayed weaker $\epsilon$ versions follow. The very large fixed power of $\log\log X$ makes this an asymptotic structural estimate. The pointwise shifted-factor tests above can be used directly at finite inputs.

The only prime-distribution input is the fixed-modulus Mertens estimate. For a reference, see Williams, *Mertens' theorem for arithmetic progressions*, Journal of Number Theory 6 (1974), 353–359. The pointwise criteria apply to each integer separately. The remaining individual integers still require a witness. [Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).

Reproduce both full arithmetic tables with `node verify-offset-groups.mjs > recomputed.json` followed by `diff -u fixed-shifts-72.json recomputed.json`. The Lean module `RegisteredShiftFamily.lean` proves the direct-factor implication and the simultaneous pointwise bound in the original bounded-witness form for the 72 displayed moduli.
