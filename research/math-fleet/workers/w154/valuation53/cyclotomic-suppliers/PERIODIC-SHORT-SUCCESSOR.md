# Restricting the first successor of the shorter path

Let the hypotheses and notation be those of [the first-omission theorem](PERIODIC-FIRST-MISSING.md). In a free component at binary level $t=1$, with odd support size and non-squarefree index $d$, write $s=d/\operatorname{rad}(d)>1$, $F=s+1$, $b=\nu_2(F)$, and $X=4^s$. Then
\[
315\cdot 2^{13}=2{,}580{,}480\mid s+1.
\]
For $d=q^e$, also $8192\mid q+1$, since $e-1$ is odd and $(q^{e-1}+1)/(q+1)$ is odd.

## Proper divisors on short-path extensions

The shorter complete path ends at $h=4X-3=4^F-3$. If its next chosen edge is dyadic with exponent $m$, the resulting prime is $2^m h-1$ at binary rank $m+2$. Write $D_0=2^{\nu_2(m+1)}$. If $D_0\mid F$, reduction modulo $C=2^{D_0}+1$ gives $4^F=2^{2F}\equiv1$ and $2^{m+1}\equiv-1$. Thus $C\mid2^m h-1$. It is a proper divisor since $D_0\le m+1$ and $h\ge 5$. Every dyadic first extension of $h$ therefore has rank $1\pmod {2^{b+1}}$.

Use this condition only if the entire visible rank interval $[j,j+D]$ misses that class. Suppress all visible dyadic extensions from the initial $h$, while retaining the previous upper bound for its first post-horizon extension, and for a nondyadic extension with multiplier at least $X$. All other endpoints keep their original tests. Whether to suppress the visible extensions is decided at the **actual** $j$. Once decided, the signed modular transitions may run at any representative of $j\pmod{2P}$, with exactly the same continuation bounds and missing unit jump.

## Excluding two valuations

The initial first-missing computation gives $j\equiv1,3,433,1153\pmod{2520}$. For each $b$ below, put $J=4\cdot2^b+1$ and examine all such $13\le j\le J$. All tested periods $P$ divide $315\cdot2^b\mid F$. The earlier proof requires $X>9\cdot2^{j+D+2}$, which holds throughout since $j\le4F/315+1$, $D\le72$, and $F\ge645120$.

| $b$ | $J$ | Survivors after $P=10080,D=24$ | Survivors after $P=10080,D=48$ | Survivors after $P=40320,D=72$ |
|---:|---:|---|---|---|
| 11 | 8193 | 5041, 5043 | none | |
| 12 | 16385 | 5041, 5043, 10081, 10083, 15121, 15123 | 10081, 10083 | none |

An independent implementation reproduced the final two exclusions at $b=12$ in 521 and 415 states. With no possible first omission at or below $J$, the prime $p_J$ must occur. As in the previous theorem, $2^{2^{b+1}}+1$ is a proper divisor of this vertex. This excludes $b=11$ and $b=12$. Combining this with $645120\mid F$ proves the stated divisibility.

Run `node periodic_short_successor.mjs` to reproduce [the complete arithmetic receipt](periodic-short-successor-replay.json), including every live branch after every period and the full initial residue period. The short-successor factorization applies for arbitrary $b$. The reported exhaustive exclusions here are for 11 and 12.
