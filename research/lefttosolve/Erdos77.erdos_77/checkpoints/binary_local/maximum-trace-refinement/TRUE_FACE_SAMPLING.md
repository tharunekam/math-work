# Feasibility with off-diagonal Ramsey capacities

Fix $m=2t$, where $t>0$, and an integer $D\ge0$. Give each of $D$ distinct labels a partition of the $m$ pins into two parts of size $t$. Including both parts gives $2D$ labeled traces. Every coordinate occurs exactly $D$ times.

There are $A=\binom{2t-1}{t}$ possible partitions. A proper $j$-face $T$ contains a member of exactly $h_j=\binom jt$ partitions. Each $t$-subset of $T$ determines one partition. A proper face cannot contain both parts. Under independent uniform choices, the load of $T$ has mean $D h_j/A$. Counting trace–face incidences shows that every fixed family has this same average over its $j$-faces. The full face has load $2D$, and each face missing one coordinate has load exactly $D$.

For common capacity $b_j$ on all $j$-faces, the necessary inequalities are
\[
 b_{2t}\ge 2D,\qquad b_{2t-1}\ge D,\qquad
 A b_j\ge D h_j\quad(0\le j<2t).
\]
At the Ramsey index $k=2t+1$, use $D=R(k,k)-1$ and $b_j=R(j+1,k+1)-1$.

## An integer sufficient condition

Handle the full and one-deletion faces by their exact loads. Omit the layers with $j<t$ or $b_j\ge D$. For the remaining layers $J$, put $c_j=b_j+1$, choose an integer $q\ge1$, and take $M=\max_{j\in J}c_j$. When $J$ is empty, any choices work. Otherwise the following strict inequality suffices for a single family satisfying every capacity simultaneously.
\[
 \sum_{j\in J}\binom{2t}{j}(q+1)^{M-c_j}q^{c_j}(qA+h_j)^D
    < A^D(q+1)^M q^D.
\]

For each face, give a hit the factor $q+1$ and a miss the factor $q$. Summing over one further partition contributes $qA+h_j$. Summing the product over all length-$D$ words gives its $D$th power. Multiply the contribution of each face by $(q+1)^{M-c_j}q^{c_j}$ and sum over faces. A word reaching a forbidden count $c_j$ in any face contributes at least $(q+1)^M q^D$. The displayed strict inequality guarantees a word below this threshold. An algorithm constructs one by repeatedly choosing a partition with minimum conditional score. The arithmetic uses integers throughout.

## Distance from the necessary layer mean

For $D>0$ the load $X$ of a proper $j$-face has the binomial distribution $\operatorname{Bin}(D,h_j/A)$. Hoeffding’s inequality gives $\Pr[X-\mathbb E X\ge a]\le\exp(-2a^2/D)$. There are fewer than $2^{2t}$ nonconstant faces. Thus allowing each proper face its rounded-up mean plus $\sqrt{D(2t+1)\ln 2/2}$ suffices. Zero labels give zero load. Dividing by $D$ gives relative allowance $O(\sqrt{t/D})$. For the actual Ramsey choice, the disjoint union of $k-1$ cliques of size $k-1$ gives $D\ge(k-1)^2$. The relative allowance tends to zero. Erdős’s probabilistic lower bound yields exponential decay in $k$.

The eight integer comparisons in the census use explicit capacities. Five include a constructed word and all face counts. For $2t=14$ and $D=1024$ the exact integer certificate guarantees a simultaneous allowance of 50 above the rounded-up layer means. Applying the criterion at an arbitrary actual Ramsey index still requires bounds on its off-diagonal numbers. A coloring among the labeled vertices would impose further constraints.

Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, JASA 58 (1963), Theorem 1. [DOI](https://doi.org/10.1080/01621459.1963.10500830)


## Balanced sampling and an exact hypergeometric certificate

Divide $D=aA+r$, where $0\le r<A$. Put $a$ copies of every partition in the model, then select $r$ **different** partitions. Every $j$-face now has load $a h_j+X_j$, with $X_j$ hypergeometric of parameters $(A,h_j,r)$. For a fixed proper face, exactly
\[
 \sum_{i>b_j-a h_j}\binom{h_j}{i}\binom{A-h_j}{r-i}
\]
of the $\binom A r$ possible residual subsets exceed capacity. Hence the following strict inequality is a sufficient certificate:
\[
  \sum_{j=t}^{2t-2}\binom{2t}{j}
      \sum_{i>b_j-a h_j}\binom{h_j}{i}\binom{A-h_j}{r-i}
       < \binom A r.
\]
Take out-of-range binomial terms to be zero. The left side counts pairs consisting of a failing subset and a face it violates. If the inequality holds, at least one subset has no violations. For zero residue each layer equals its necessary average exactly. The same happens whenever the relevant block design has the required strengths.

For simultaneous approximation, expose the $r$ chosen partitions if $r\le A/2$, or expose the $A-r$ omitted partitions otherwise. Hoeffding's without-replacement comparison (Theorem 4) applies to the upper or lower tail, respectively. The additive allowance is consequently $\sqrt{\min(r,A-r)(2t+1)\ln 2/2}$ for positive residue. This estimate accounts only for the layers with nonconstant loads. One-deletion and full loads stay exact.

Separate integer arithmetic verifies twelve examples with $2t$ between 4 and 18. At $t=5,D=256$ the independent-choice bound allowed 22, while balanced sampling gives a certified allowance of two. At $t=9,D=32768$ it gives 98. For $t=3,D=73$, exactly 60 of the 120 residual subsets attain every rounded-up mean with zero additional allowance. For $t=3,D=75$, 162 of 252 subsets meet the certificate with allowance one.
