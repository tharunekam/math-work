# Erdős 39 and its dyadic block hypothesis

The catalog assertion is logically equivalent to the arbitrary-envelope hypothesis `Erdos39.erdos_39.R2.H1`. In the direction from the catalog assertion to the blocks, one family works simultaneously at every scale and separates all pairs of distinct scales. This equivalence leaves the truth of the catalog assertion open.

At canonical commit `1a2df0ad7cafa9b1c04c903310e3f1a9ddf0e6c1`, R2.H1 asks for integers $g_j\ge1$ with $g_j^r\le2^j$ eventually for each integer $r\ge1$, and an initial index $J_0$. For every cutoff $N$ it asks for a family of finite Sidon blocks in $[2^j,2^{j+1})$ satisfying $2^j\le |B_j|^2 g_j^2$ for $J_0\le j\le N$. The difference condition applies to $i<j$ with $2^j\le(2^i\cdot 4g_j)^2$. The upstream theorem `main` gives R2.H1 and R2.H2 together as sufficient conditions for the exact catalog statement. The upstream theorem `OMA.solution` supplies R2.H2. This proves the implication from R2.H1 to the catalog assertion. [R2 definition and theorem](https://github.com/lefttosolve2/open-math-agents/blob/1a2df0ad7cafa9b1c04c903310e3f1a9ddf0e6c1/reductions/Erdos39.erdos_39.R2.lean#L520-L549) · [H2 proof](https://github.com/lefttosolve2/open-math-agents/blob/1a2df0ad7cafa9b1c04c903310e3f1a9ddf0e6c1/proofs/Erdos39.erdos_39.R2.H2.lean)

## From one infinite Sidon set to all scales

Assume the catalog assertion. Remove zero from its infinite Sidon set and enumerate the remaining elements as $a_1<a_2<\cdots$. This preserves the count on every $[1,X]$. Write $n_j=|A\cap[1,2^j]|$. For each $0<\eta<1/2$, the asserted big-O bound gives $n_j\ge c_\eta 2^{(1/2-\eta)j}$ eventually for some $c_\eta>0$.

Take $t_j=\lfloor n_j/((j+1)(j+2))\rfloor$ and $R_j=\sum_{i=0}^j t_i$, with $R_{-1}=0$. Since $n_i\le n_j$ for $i\le j$, telescoping gives $R_j\le n_j(1-1/(j+2))\le n_j$. If $t_j>0$, translate the marks of ranks $R_{j-1}+1$ through $R_j$ so their first mark is $2^j$. Their minimum was at least 1 and their maximum at most $2^j$, so the translated block lies in $[2^j,2^{j+1})$. If $t_j=0$, put $B_j=\{2^j\}$ and consume no ranks.

Each block is Sidon. In a Sidon set, $x-y=u-v>0$ implies $x=u$ and $y=v$ by comparing $x+v=u+y$. The opposite matching would force $x=y$. Translation preserves internal differences. Distinct rank intervals are disjoint, and singleton blocks contribute no positive difference. Therefore the sets of positive differences of $B_i$ and $B_j$ are disjoint for every $i<j$.

Put $m_j=|B_j|=\max(1,t_j)$ and $g_j=\lceil 2^{j/2}/m_j\rceil$. This gives $g_j\ge1$ and $2^j\le m_j^2g_j^2$ for all $j$. Fix $r\ge1$ and choose $\eta=1/(4r)$. The quantity $n_j/((j+1)(j+2))$ tends to infinity, so eventually its floor is at least half its value. Hence
$$
g_j\le1+\frac{2}{c_\eta}(j+1)(j+2)2^{\eta j}\le 2^{2\eta j}
$$
eventually, since an exponential dominates the polynomial. Thus $g_j^r\le 2^{j/2}\le2^j$ eventually. Take $J_0=0$ and the same family for every $N$. This proves R2.H1. The separate child prescribing $g_j=(j+2)^2$ imposes a specific rate that this construction need not attain. [Fixed-envelope child](https://github.com/lefttosolve2/open-math-agents/blob/1a2df0ad7cafa9b1c04c903310e3f1a9ddf0e6c1/reductions/Erdos39.erdos_39.R2.H1.R1.lean)

## Preserving a prescribed polynomial loss

Suppose instead that $n_j\ge c F_j$ eventually, where $c>0$, $\beta>0$, $p\ge0$ and $F_j=2^{\beta j}/(j+1)^p$. Choose $q$ strictly between $2^{-\beta}$ and 1. Because $F_{j-1}/F_j\to2^{-\beta}$, choose $J$ so that the source bound holds from $J$ onward and $F_{j-1}\le qF_j$ for $j>J$. Allocate zero ranks before $J$ and $t_j=\lfloor c(1-q)F_j\rfloor$ thereafter. For $j\ge J$ the cumulative demand is bounded by
$$
\sum_{i=J}^j t_i\le c(1-q)F_j\sum_{d=0}^{j-J}q^d\le c F_j\le n_j .
$$
The same placement therefore gives globally separated internal differences. Its block sizes are at least $c(1-q)F_j/2$ eventually. Singletons at the finitely many zero quotas give a positive lower bound after adjusting the constant for early scales. Hence $|B_j|\ge C 2^{\beta j}/(j+1)^p$ at every scale for some $C>0$. The polynomial exponent is preserved. Separate translations control within-block differences across scales; the catalog implication uses the upstream coding and gluing theorem.
