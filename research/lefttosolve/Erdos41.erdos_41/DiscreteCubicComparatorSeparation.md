# Fully discrete separation from a translated rational cubic

Let $f:\mathbb N\to\mathbb N$ be strictly increasing, with ordinary $B_3$ range. Take any positive denominator $q$, numerator $p\ge0$, integer $D$ with $p\le qD$, and integer physical translation $t$. Set
$$
   m=1200D+151,\quad K\ge150\cdot4^m,\quad N=5K2^m.
$$
If $\mathcal B$ contains every index $1\le i\le N$ for which
$$
               |q(f(i)-t)-p i^3|>pK^3,
$$
then the pinned Lean theorem `CubicComparatorSeparation.many` proves
$$
                   450|\mathcal B|(N+1)^2\ge K^3 .
$$
The excluded sites may be chosen in advance or from the data. The conclusion holds for every moving rank window by applying the theorem to its translated enumeration, and for each strictly increasing subsequence of the row. The count gives a positive proportion at all these prefix lengths for fixed $D$, uniformly in the rational comparator with $p/q\le D$. On multiples $N=5K2^m$ the bad proportion is at least $[1800(5\cdot2^m)^3]^{-1}$. Each such rank has error more than $(p/q)K^3$ when $\mathcal B$ is the actual exception set. For an arbitrary longer rank horizon one can restrict to the preceding admissible multiple. This is a finite integer counterpart to the signed integral proof in *AllRankFourSumDeficits.md*. It proves separation of quantile profiles, without resolving the unrestricted liminf.

For the proof, at each scale $s=2^jK$, $0\le j<m$, take $s\le i<2s$ and $2s\le j'<3s$. The negative rank ranges over $\lfloor K^3/(75s^2)\rfloor$ consecutive values starting at the least $k$ with $k^3\ge i^3+j'^3$. It exceeds both positive ranks and all these cube differences lie in $[0,K^3]$. Each layer supplies at least $K^3/150$ distinct model triples, and layers have disjoint first-coordinate ranges. Good triples of physical sites have distinct signed outputs in $[t-4DK^3,t+4DK^3]$ by $B_3$. Each excluded rank can destroy at most $3(N+1)^2$ model triples. Combining these two bounds with the stated $m$ gives the result. All indexing, integer cube search, leaf counts, pruning, and constant arithmetic are checked against Lean 4.33.1 using the original list-form $B_3$ predicate. The associated receipts record the actual axiom output, commands, source and object hashes.
