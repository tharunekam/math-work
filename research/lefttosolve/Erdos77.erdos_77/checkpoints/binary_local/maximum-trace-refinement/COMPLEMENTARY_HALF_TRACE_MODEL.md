# A middle-layer obstruction with every binomial face cap

Let $k=2t+1$ with $t\ge1$, let $|I|=2t$, and let $D$ be any nonnegative integer with
\[
 D\le\tfrac12\binom{2t}{t}\binom{k}{t}.
\]
There is a family of exactly $2D$ labeled traces in $I$. Every trace has size $t$, every coordinate occurs exactly $D$ times, and simultaneously for every $T\subseteq I$,
\[
 1+\#\{x:J_x\subseteq T\}\le\binom{k+|T|}{|T|}.
\]

### Construction

Partition the $t$-subsets of $I$ into complementary pairs. Each pair has exactly one member containing a fixed coordinate. Give each pair a separate slot for each of the $\binom{k}{t}$ labels. Choose any $D$ slots. From each selected slot take both complementary traces, keeping the slot label on both. Distinct slots produce distinct labeled traces.

Exactly one member of each pair contains a given coordinate, so every coordinate occurs $D$ times. If $|T|=j$, at most $\binom jt\binom kt$ of the labeled traces lie in $T$. Indeed, a trace inside $T$ determines its $t$-subset there and its label. The empty replacement and every replacement of $t$ coordinates of $T$ by a labeled $t$-subset of a disjoint $k$-set give distinct $j$-subsets of a $(k+j)$-set. Consequently $1+\binom jt\binom kt\le\binom{k+j}{j}$.

### Application to the actual Ramsey threshold

Both central binomial coefficients are at least their row averages. Since $2t=k-1$, the available number of slots is at least $4^k/[4k(k+1)]$. Campos, Griffiths, Morris and Sahasrabudhe proved $R(k,k)\le (4-\epsilon)^k$ for a fixed $\epsilon>0$. Thus the exact finite model accommodates $D=R(k,k)-1$ at every sufficiently large odd $k$. [Campos–Griffiths–Morris–Sahasrabudhe, *An exponential improvement for diagonal Ramsey*, Annals of Mathematics](https://annals.math.princeton.edu/2026/203-3/p04).

In particular, even the simultaneously imposed Pascal upper bounds for every individual trace face, the maximum permitted clique size $k-1$, and every individual incidence cap $D$ allow $2D$ external vertices. They cannot alone force a neighborhood smaller than $2D$. The construction describes a trace family. Extension to a two-color avoiding graph, edges between vertices outside the clique, and the exact off-diagonal Ramsey face caps impose potentially stronger constraints. The asymptotic application invokes the published exponential bound. The finite Lean verification and computational census are tracked separately.
