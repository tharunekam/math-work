# A diagonal jump constrains nearby off-diagonal Ramsey numbers

Let $R_k=R(k,k)$, $D=R_k-1$, and $h=\lfloor(R_{k+1}-2)/2\rfloor$. A graph on $R_{k+1}-1$ vertices avoiding both $(k+1)$-cliques has a color neighborhood of size at least $h$. If $R(m,k+1)\le h$, that neighborhood contains a clique of $m$ pins in its own color. Keep the outside neighborhood of size at least $h-m$. Each pin misses at most $D$ of these neighbors. All $r$-pin common neighborhoods contain fewer than $R(k-r,k+1)$ vertices, since their red cliques can extend by the pins and the original center. Applying the discrete supporting line yields, for $d\le m$ and $1\le r\le k$,
\[
 (h-m)\left[\binom d r+(m-d)\binom d{r-1}\right]
 \le\binom mr\,[R(k-r,k+1)-1]+mD\binom d{r-1}.
\]
The expression $h-m$ uses natural subtraction. This is a constraint on true Ramsey numbers with no free graph or maximum-clique variable.

For $k\ge256$ the already-verified finite first-moment estimate and the Erdős–Szekeres bound imply $R(m,k+1)\le D$ for all $1\le m\le\lfloor k/32\rfloor+1$. In particular the displayed constraint applies on every doubled diagonal step in that range of pin counts. The threefold and fourfold cases below use $d=20,m=61$ and $d=38,m=77$, respectively. The original Erdős first-moment lower bound supplies $D\ge2^{18}$ at both cutoffs.

| Diagonal input | Cutoff | Consequence for distance two | Consequence for distance three |
| --- | ---: | --- | --- |
| $R_{k+1}\ge3R_k$ | $k\ge1920$ | $4D\le25[R(k-2,k+1)-1]$ | $D\le20[R(k-3,k+1)-1]$ |
| $R_{k+1}\ge4R_k$ | $k\ge2432$ | $49D\le100[R(k-2,k+1)-1]$ | $6D\le25[R(k-3,k+1)-1]$ |

Fix integers $q<p$, $r\ge1$ and integers $a,b,u,v$ with positive denominators. Assume $a/b<1-q/p$ and $u/v<(p/q)(a/b)^r$. The finite rational profile implies an actual eventual statement: for all sufficiently large $k$, $pD\le qh$ forces $uD\le v[R(k-r,k+1)-1]$. The proof picks $t=(b+1)r$, $m=pt$ and $d=(p-q)t$. The product bounds $a(pt-i)\le b((p-q)t-i)$ for $0\le i<r$ imply
\[
 a^r\binom{pt}{r}\le b^r\binom{(p-q)t}{r}.
\]
Cancellation absorbs the $D$-terms from the affine inequality. The remaining constant depends only on the chosen parameters and is absorbed by the strict integer margin since $D\ge k-1$. The Lean source exhibits its threshold explicitly in the proof.

Consequently, on any subsequence with lower limit $L>2$ of the actual consecutive growth ratios,
\[
 \liminf\frac{R(k-r,k+1)}{R_k}
 \ge \frac{L}{2}\left(1-\frac2L\right)^r.
\]
For each rational $1<p/q<L/2$ the half-degree condition holds eventually. Approximate $1-q/p$ from below with $a/b$, then approximate $(p/q)(a/b)^r$ from below with $u/v$, and let $p/q$ increase to $L/2$. At distance one this recovers the rearranged Pascal bound. At distances two and larger it forces a positive fraction even when repeated Pascal subtraction gives zero. The claim concerns the indices on which the input growth occurs; it does not require any given jump size to occur infinitely often. The endpoint and value of the normalized diagonal limit remain unresolved.
