# Extending a finite Sidon set by separating the parities

Let $F$ and $B$ be finite Sidon sets of nonnegative integers. Seek a subset $T$ of $B$ for which $2F\cup(2T+1)$ is Sidon. A collision of two odd sums (an even mark plus an odd mark on both sides) occurs exactly when the positive differences of $F$ and $T$ intersect. Each even sum is either the sum of two even marks or of two odd marks. Within either group the Sidon property holds. Between the groups there is a collision exactly when a sum of two elements of $F$ equals one plus a sum of two elements of $T$. Doubled elements count as sums.

This is an exact independent-set problem on $B$. Forbid a vertex $v$ if $2v+1\in F+F$. For distinct vertices $u<v$, forbid the pair if $v-u\in\Delta^+F$ or $u+v+1\in F+F$. A set $T$ has no forbidden vertex or pair precisely when the combined set is Sidon. The dyadic rank caps additionally impose lower quotas on the number of selected marks below each cutoff.

## Finite experiment at coefficient one

The companion JSON contains 108 deterministic runs. For each listed $m$, take the first $m+1$ marks of the stored greedy witness D1-H9.json and discard its mark 1 to form $F$. Test $m$ in $\{100,116,132,148,164,180\}$.

For each prime $p$ in $\{1381,1601,1801,2003,2203,2341\}$, let $g$ be the least primitive root modulo $p$, and $M=p(p-1)$. Define $s_i=i+(p-1)((i-g^i)\bmod p)$ for $0\le i<p-1$. These residues are Sidon modulo $M$. A nonzero index difference modulo $p-1$ fixes $g^{i-j}$, and the residue difference modulo $p$ then determines $g^j$ uniquely since $g^{i-j}-1\ne0$.

For each phase $t$ in $\{0,\lfloor p/3\rfloor,\lfloor p/2\rfloor\}$ take the standard representatives of $s_i-s_t\bmod M$ as $B$, discarding any $v$ with $2v+1>11\cdot4^{10}$. Visit the remaining vertices in increasing order. Select a vertex if it is allowed and has no forbidden pair with any earlier selection. The JSON records the largest consecutive passing horizon and cumulative populations at horizons 7 through 10.

Of these 108 runs, 73 passed every cap through horizon 7 and 35 passed through horizon 6. None passed horizon 8. The trial with the largest final population had 1,046 marks below the horizon-10 cutoff but only 148 below the horizon-8 cutoff, which requires 257. The best horizon-8 population in the experiment was 215. The greedy Sidon witness already on this branch passes all caps through horizon 9. Different phases, choices of $F$, graph-independent sets, or block constructions may perform better. No infeasibility certificate follows from the experiment.
