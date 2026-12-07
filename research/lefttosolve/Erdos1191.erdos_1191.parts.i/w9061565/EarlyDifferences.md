# Positive differences represented before the square of the gap

For a Sidon set $A\subseteq\mathbb N$, each represented positive difference $d$ has a unique pair $a<b$ with $b-a=d$. Let $E_A(W)$ count those $1\le d<W$ for which $b<d^2$.

Suppose the enumeration of $A$ has integer cap coefficient $D$, meaning $a_{2^k}\le D(k+1)4^k$ for all $k$. Then for every sufficiently large $W$,

$$
W\le3072(D+1)E_A(W).
$$

Consequently, if the represented differences satisfying $b<d^2$ have lower density zero, the registered Erdős 1191(i) lower limit is zero. The hypotheses allow $A$ to represent every positive integer.

## The finite estimate

Choose $W_k=(D+1)(3k+1)4^{2k}$, $P=4^{2k}$, and $T=W_k4^k$. At every scale $0\le r\le k$, the mark of index $2^{2k+r}$ lies below $W_k4^r$. Apply the finite block inequality to $F=A\cap[0,T)$ with normalized count $2^{2k}$. It yields
$$
(k+1)P\le4|F|+8D_F(W_k),
$$
where $D_F$ counts all represented positive differences of $F$ below the given width.

For large $k$, $2T\le P^2$ and $|F|\le2P$ by Sidon pair counting. Each difference of $F$ larger than $P$ has its larger endpoint below $T\le P^2<d^2$. The remaining differences account for at most $P+1$ labels. For $k\ge\max(47,6(D+1))$ the preceding inequalities give $(k+1)P\le16E_A(W_k)$ and hence $W_k\le48(D+1)E_A(W_k)$. Consecutive $W_k$ have ratio at most 64, and $E_A$ is nondecreasing, giving the displayed bound at every large integer width.

## Full difference coverage with sparse square-bounded representations

The following example shows why keeping the endpoint restriction enlarges the class treated by the conclusion. Begin with $F_0=\{1\}$. At stage $n\ge1$, let $d_n$ be the least positive difference missing from $F_{n-1}$ and $m=\max F_{n-1}$. Choose an integer $M_n$ larger than $2m+2d_n$, $d_n^2$, and $2^{2^n}$. Adjoin $M_n$ and $M_n+d_n$.

The new internal difference is $d_n$. Every difference between a new and an old mark is greater than both $m$ and $d_n$. Two differences ending at the same new mark agree only for the same old mark. Equality between a difference ending at $M_n$ and another ending at $M_n+d_n$ would represent $d_n$ as a difference of two old marks. Thus every stage and its infinite union are Sidon. Since the least missing difference strictly increases at each stage, the union represents every positive integer.

The designated representation of $d_n$ ends beyond $d_n^2$. Any remaining difference below $W$ joins different stages. If its later stage is $n$, its size exceeds $M_n/2$, so $M_n<2W$. The growth imposed on $M_n$ leaves at most $O(\log\log W)$ possible stages and at most $O((\log\log W)^2)$ such pairs. In particular this perfect difference set has *upper* density zero for the positive differences counted by $E_A$. This construction and count are paper arguments.

W69's earlier unrestricted difference-multiple bound includes an upper cutoff on the larger endpoint in terms of the testing width. The formulation here uses a cutoff in terms of the individual difference and supplies a Lean implication in the original counting convention. [Earlier W69 estimate](https://github.com/tharunekam/math-work/blob/38ecde28295185987a03138499d10d1555ffb12c/research/lefttosolve/Erdos1191.erdos_1191.parts.i/MODULAR-DIFFERENCES.md)
