# Short first-hit certificates are carried by a summable set of moduli

Let $q_1<q_2<\cdots$ be positive integers with arbitrary residues $a_i\bmod q_i$. Write $C_i=[a_i]_{q_i}$ for the full congruence class, $B_i=\{n\ge q_i:n\in C_i\}$, and $F_i=C_i\setminus\bigcup_{j<i}C_j$. These full first-hit sets are pairwise disjoint, and their activated points are $E_i=F_i\cap[q_i,\infty)\cap\mathbb N$. The underlying first-hit reduction is due to Chojecki and appears in the worker's existing FirstHitBounds.md.

For each nonempty $F_i$, let $h_i$ be the least positive integer $h$ for which some full residue class modulo $q_i h$ lies in $F_i$. This always exists because $F_i$ has finite period $\operatorname{lcm}(q_1,\ldots,q_i)$. More generally, containment of a nonempty full class modulo $d$ in $C_i$ forces $q_i\mid d$. Thus $h_i$ minimizes over all possible certificates, not just those from a chosen common partition. The witnessing residue can be anywhere in the class. Set $h_i=\infty$ when $F_i$ is empty.

**Theorem.** Set $R(x)=\sqrt{\log x\,\log\log x}$ for $x\ge3$ and $c=\sqrt{3}/2$. For every fixed $0\le a<c$, the set

$$
  S_a=\{i:q_i\ge3,\ h_i\le\exp(aR(q_i))\}
$$

satisfies $\sum_{i\in S_a}1/q_i<\infty$. In fact for every $0<\gamma<c-a$, uniformly over the input system for large $Q$,

$$
  \#\{i\in S_a:Q\le q_i<2Q\}
       \ll_{a,\gamma} Q\exp(-\gamma R(Q)).
$$

**Proof.** For every indicated row choose one witnessing full cylinder of period $d_i=q_i h_i$. Pick one chosen cylinder for each distinct period $d\in\mathcal D$. The resulting full congruence classes are pairwise disjoint, because each was selected from a different $F_i$. They have distinct periods bounded by $N=2Q\exp(aR(2Q))$.

Let $f(x)$ be the largest size of a family of pairwise disjoint congruence classes with distinct positive periods at most $x$. The published upper bound of de la Bretèche, Ford and Vandehey, Theorem 1, states

$$
  f(x)\le x\exp\bigl((-c+o(1))\sqrt{\log x\,\log\log x}\bigr),
  \qquad c=\sqrt3/2 .
$$

Hence $|\mathcal D|\le f(N)$. If more than one original row selected the same period $d$, its distinct original moduli are all divisors of $d$. Their multiplicity is at most the divisor count $\tau(d)$. For each fixed integer $k>1$, Hölder gives

$$
  \#\{i\in S_a:Q\le q_i<2Q\}
  \le \sum_{d\in\mathcal D}\tau(d)
  \le f(N)^{1-1/k}\left(\sum_{d\le N}\tau(d)^k\right)^{1/k}.
$$

For completeness, $\sum_{d\le N}\tau(d)^k\le N(1+\log N)^{2^k-1}$. To see $\tau(d)^k\le\tau_{2^k}(d)$, consider a prime exponent $e$ in $d$. Each ordered $k$-tuple of integers between $0$ and $e$ yields $e$ subsets of $\{1,\ldots,k\}$, one for each level $t=1,\ldots,e$, recording which coordinates are at least $t$. The multiplicities of the $2^k$ possible subsets sum to $e$ and recover each coordinate by summing the multiplicities of subsets containing it. This gives an injection into the weak compositions of $e$ into $2^k$ parts. Multiply over primes. Finally, $\sum_{d\le N}\tau_m(d)$ counts $m$-tuples of positive integers of product at most $N$. Sum trivially over the last coordinate to obtain at most $N(\sum_{n\le N}1/n)^{m-1}$.

Substitution in the preceding bound yields $N\exp((-c(1-1/k)+o(1))R(N))$. We have $\log(N/Q)=(a+o(1))R(Q)$, $R(N)/R(Q)\to1$, and $\log\log N=o(R(Q))$. Choose fixed $k$ large enough that $c(1-1/k)>a+\gamma$. This proves the displayed estimate. On the dyadic block $Q=2^j$ the reciprocal sum is $O(\exp(-\gamma R(2^j)))$, a summable bound in $j$. ∎

**Effect on the density problem.** For every $X$ the activated row $B_i$ contains at most $X/q_i$ integers up to $X$: each such integer has a distinct positive quotient $\lfloor n/q_i\rfloor\le X/q_i$. Thus for any $J$

$$
 \frac1X\#\left([1,X]\cap\bigcup_{i\in S_a,\, i>J} B_i\right)
 \le \sum_{i\in S_a,\,i>J}1/q_i \longrightarrow 0 .
$$

The same holds for the union of $E_i$ with those fixed original labels, since $E_i\subseteq B_i$. Every finite union of either kind is eventually periodic. Both unions therefore admit finite-prefix approximation in upper ordinary density, hence also in upper logarithmic density. Their limiting densities are the limits of their respective finite-prefix densities. In particular all points in the activated row are controlled, although just one full witness cylinder was required. For any fixed $a<c$, a failure of the proposed finite-prefix logarithmic density must persist among the remaining original first-hit labels with $F_i\ne\varnothing$ and $h_i>\exp(aR(q_i))$. The theorem gives no upper bound for the mass of those remaining labels.

**An explicit arithmetic certificate test.** For a positive $h$ and integer $n$ with $n\equiv a_i\bmod q_i$, the class $[n]_{q_i h}$ is contained in $F_i$ precisely when $\gcd(q_i h,q_j)\nmid(n-a_j)$ for every $j<i$, by the generalized Chinese remainder theorem. For instance it suffices to find a single $h\le\exp(aR(q_i))$ for which the relative density bound

$$
 \sum_{\substack{j<i\\a_i\equiv a_j\ (\mathrm{mod}\,\gcd(q_i,q_j))}}
   \frac{\gcd(q_i,q_j)}{\gcd(q_i h,q_j)} < 1
$$

holds. Among the $h$ subcylinders $[a_i+q_i t]_{q_i h}$, the fraction meeting a compatible $C_j$ equals the summand. Indeed $q_i t\equiv a_j-a_i\bmod g$, $g=\gcd(q_i h,q_j)$, is soluble exactly under the compatibility condition and occupies one class modulo $g/\gcd(q_i,q_j)$, a divisor of $h$. A union bound leaves a disjoint subcylinder. This test depends only on the prior moduli and their pairwise compatibility with the current residue. No enumeration of first-hit integers or proof that every survivor has a short witness is required. The estimate is sufficient, and it can be replaced by an exact count on the $h$ subcylinders.

## Sources

Régis de la Bretèche, Kevin Ford and Joseph Vandehey, “On non-intersecting arithmetic progressions”, *Acta Arithmetica* **157** (2013), 381–392, Theorem 1. The authors define $L(\alpha,x)=\exp(\alpha\sqrt{\log x\,\log\log x})$ and obtain the upper constant $\sqrt3/2$ with that normalization. [Author's paper](https://www.ford126.web.illinois.edu/wwwpapers/NAP.pdf)

Przemysław Chojecki, “Truncated Congruence Sieves and Erdős Problem 25”, March 2026, gives the full first-kill and quotient-sieve description for this problem. [Paper](https://www.ulam.ai/research/erdos25.pdf)
