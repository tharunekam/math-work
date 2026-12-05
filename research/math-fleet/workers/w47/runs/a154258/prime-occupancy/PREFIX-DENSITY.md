# Many distinct prime witnesses in every large initial segment

Let $L=\lfloor\log_2 X\rfloor$. The statement in `ExactPrefixDensity.lean` asserts that for $L\ge13000$, a duplicate-free list of integers in $(300,X]$ has cardinality at least $X/(20\cdot2^{43}L)$. Each listed integer has more than $L/258000$ different odd prime summands. Every displayed witness has $s,t>L/43$, an odd $F_s$, and $p+F_s+F_t^2=n$.

At scale $m=42N+44$, let $P$ be the number of odd primes through $2^m$. The previously checked elementary binomial estimate gives $2^m\le5mP$. The periodic grid with period three and seed indices one and zero produces exactly $N^2$ different shifts $F_s+F_t^2\le2^m$. Both indices exceed $N$, and $s\equiv1\pmod3$ ensures $F_s$ is odd. Pairing each shift with each allowed prime yields $N^2P$ incidences in $2^{m+1}+1$ output bins. Each bin contains at most $N^2$ incidences. Each shift determines a unique prime there, and conversely each prime determines its shift.

The inequality

$$
(2^{m+1}+1)\lfloor N/3000\rfloor+
\lfloor P/4\rfloor N^2<N^2P
$$

forces more than $P/4$ bins to have more than $N/3000$ distinct primes each. Their inputs exceed 300 because both displayed indices exceed 300 and $F_s\ge s$ for $s\ge5$. For $N=\lfloor(L-45)/42\rfloor$ one has $m+1\le L<m+43$ and $2^{m+1}\le X<2^{43}2^m$. Substitution yields the stated constants.

This argument uses only the official pinned Mathlib and the elementary W47 prime supply. The arithmetic-progression PNT is used for the separate proportional-window statement. The universal A154258 assertion for every integer greater than 300 remains open.
