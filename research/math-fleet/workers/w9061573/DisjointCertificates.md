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

## A local strengthening allowing many intersections

Fix $a,b\ge0$ with $a+b<c$. Work separately in each dyadic block $Q\le q_i<2Q$. A row qualifies if for some $h\le\exp(aR(q_i))$ and some $u\equiv a_i\bmod q_i$ the lifted cylinder $[u]_{q_i h}$ intersects at most $\exp(bR(q_i))$ of the earlier original cylinders **within this block**. No restriction is imposed on intersections with rows from smaller dyadic blocks. No $F_i$ membership is required of the witness $u$. For every $0<\gamma<c-a-b$ the number of qualifying rows is $O_{a,b,\gamma}(Q\exp(-\gamma R(Q)))$, and their reciprocals sum over all dyadic blocks. Therefore their entire activated union has finite-prefix approximation in upper ordinary density, under arbitrary residues.

Indeed, choose one lift per qualifying row, and then keep one representative lift of each distinct period $d\in\mathcal D$. In original increasing row order each representative lift intersects at most $m=\lfloor\exp(bR(2Q))\rfloor$ preceding representative lifts: each preceding lift is contained in its own original cylinder. Greedy coloring assigns at most $m+1$ colors to all representatives so that lifts of the same color are pairwise disjoint. Periods are distinct in every color. Thus $|\mathcal D|\le (m+1) f(N)$ for $N=2Q\exp(aR(2Q))$. Hölder bounds the count of original rows by

$$
  ((m+1) f(N))^{1-1/k}
  \biggl(\sum_{d\le N}\tau(d)^k\biggr)^{1/k}
  \le Q\exp\bigl([a-(c-b)(1-1/k)+o(1)]R(Q)\bigr).
$$

Take fixed $k$ sufficiently large. This establishes the estimate and its summability.

There is a direct probabilistic sufficient test for this version. Choose a given $h$ and draw $t$ uniformly modulo $h$. By the exact congruence count above, the expected number of earlier same-block rows meeting $[a_i+q_i t]_{q_i h}$ equals

$$
 \sum_{\substack{j<i,\ Q\le q_j\\a_i\equiv a_j\ (\mathrm{mod}\,\gcd(q_i,q_j))}}
 \frac{\gcd(q_i,q_j)}{\gcd(q_i h,q_j)}.
$$

If this expectation is at most $\exp(bR(q_i))$, at least one draw qualifies. More generally it suffices that any individual draw qualifies, whether or not the expectation satisfies the sufficient bound. Consequently, for each fixed $(a,b)$ with $a+b<c$, any exceptional contribution to the density problem must survive after restricting to rows for which **every** lift of relative period at most $\exp(aR(q_i))$ intersects more than $\exp(bR(q_i))$ preceding original cylinders in the same dyadic block. This is a necessary condition for either failure of logarithmic density or discrepancy from the proposed finite-prefix value. It is not a construction of either phenomenon.

**Random subcollections.** Fix a dyadic block and any distribution of random subcollections in it. In each sampled outcome suppose that every selected row has a chosen subcylinder of relative period at most $\exp(aR(q_i))$ and that those chosen subcylinders are pairwise disjoint. Their choices can vary with the outcome. The counting proof in the first theorem uses only this disjointness. Therefore for every $0<\gamma<c-a$ the expected number of selected labels, which is the sum of their individual inclusion probabilities, is $O_{a,\gamma}(Q\exp(-\gamma R(Q)))$. In particular the labels whose inclusion probabilities are at least $\exp(-bR(q_i))$ have a summable reciprocal sum if $a+b<c$. This bound requires neither independent sampling nor a common fixed set of successful lifts.

**Internal intersection partners.** Choose any subfamily of rows before processing the blocks. In each finite dyadic block, repeatedly remove any remaining row which admits a lift of relative period at most $\exp(aR(q_i))$ intersecting at most $\exp(bR(q_i))$ *other still-present original cylinders* in the chosen subfamily. Record that lift, and stop when no row qualifies. There is no prescribed order or limit on the number of removals. In reverse removal order, a recorded lift intersects at most $\lfloor\exp(bR(2Q))\rfloor$ previous recorded lifts, all of which lie in original cylinders still present at its removal. Keep one recorded representative per period and use the same greedy coloring and divisor moment. The entire collection removed in the block contains $O_{a,b,\gamma}(Q\exp(-\gamma R(Q)))$ labels. The removed original rows over all blocks therefore have summable reciprocal mass. In the remaining subfamily, at each label *every* allowed lift intersects more than $\exp(bR(q_i))$ other remaining original cylinders in that block. The conclusion applies inside any preselected collection, so the requisite intersection partners can be drawn from the same collection. This deletion rule tests all other still-present rows. The earlier-row-only rule below has a different stopping behavior.

## Repeated removal

Empty original $F_i$ can first be discarded together, without changing any union of the activated rows up to any prefix. At row $i$ with empty $F_i$, its full class is covered by the preceding full classes, whose rows are already active at each $n\ge q_i$. Induction on the prefix justifies simultaneous deletion. Every remaining $F_i$ is nonempty and can only expand when earlier rows are subsequently removed.

Now repeatedly recompute the first-hit cells on the remaining increasing sequence and remove every row satisfying the short-certificate bound with the same fixed $a$ in that round. Ignore the finitely many rows $q_i<3$ by assigning them bound $h_i\le1$ in this round rule. Each round removes its least remaining row since that row has $h_i=1$, so each fixed label is removed after finitely many rounds. Write $r_i$ for its round. For any fixed $b\ge0$ with $a+b<c$,

$$
 \sum_{\substack{i:\,F_i\ne\varnothing,\,q_i\ge3\\r_i\le\exp(bR(q_i))}}\frac1{q_i}<\infty.
$$

Indeed for $q_i\in[Q,2Q)$ there are at most $\exp(bR(2Q))$ relevant rounds. The same uniform dyadic bound applies to each round, irrespective of the remaining sequence. With $b<\gamma<c-a$ their total reciprocal mass is $O(\exp((b-\gamma+o(1))R(Q)))$ on this block, which sums over dyadic $Q$. Thus a discrepancy must persist even after disregarding all these shallow rounds. This makes no assertion that every label is removed in so few rounds.

## Sources

Régis de la Bretèche, Kevin Ford and Joseph Vandehey, “On non-intersecting arithmetic progressions”, *Acta Arithmetica* **157** (2013), 381–392, Theorem 1. The authors define $L(\alpha,x)=\exp(\alpha\sqrt{\log x\,\log\log x})$ and obtain the upper constant $\sqrt3/2$ with that normalization. [Author's paper](https://www.ford126.web.illinois.edu/wwwpapers/NAP.pdf)

Przemysław Chojecki, “Truncated Congruence Sieves and Erdős Problem 25”, March 2026, gives the full first-kill and quotient-sieve description for this problem. [Paper](https://www.ulam.ai/research/erdos25.pdf)
