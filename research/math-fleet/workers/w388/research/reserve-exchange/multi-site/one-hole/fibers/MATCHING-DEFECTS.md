# Sharp factorial lower bound when deleting k singleton-private rows exposes k+t sites

Let $M(k,r,s)$ be the exact minimum optimizing-completion count from MINIMUM-OPTIMIZERS.md. Write $t=\binom{k}{2}-s$. Thus $k+t$ sites become uncovered in addition to the original $r$ survivors when the $k$ chosen singleton-private rows are released. Assume $0\le t\le\lfloor k/2\rfloor$. Under the one-point class-intersection hypothesis the least possible total number of optimizing assignments is
$$
M(k,r,s)=\frac{1}{r!}\sum_{j=0}^{t}(-1)^j\binom tj 2^{t-j}(r+k-t-j)! .
$$
This applies as a lower bound over the fixed outside rows at every genuine prime-wheel optimum that has the stated exposure and pairwise intersection properties. The finite partition models attain equality. At $t=0$ the formula recovers the exact tight-face count $(r+k)!/r!$.

## The minimizing graph

In the graph-minimization theorem, take the complement $F$ of the comparison graph $G$. It has $t$ edges. The objective is a positive weighted sum over the independent sets of $F$. A matching of size $t$, together with $k-2t$ isolates, minimizes the number of independent sets of every size at once.

Indeed if $F$ is not a matching, choose an edge $uv$ with $\deg(u)\ge2$. Because $2t\le k$ and at least one nonisolated vertex has degree at least two, some vertex $z$ is isolated. Replace $uv$ by $zv$. An independent set of the new graph that was not independent in the old one contains $u,v$ and omits $z$. Replace $u$ by $z$ in that set; the result is independent in the old graph. It cannot collide with any unchanged set because it contains the newly forbidden pair $z,v$. The replacement is injective and preserves cardinality. Splitting edges in this way decreases $\sum_x\max(0,\deg(x)-1)$ by one at each step. This proves the comparison after finitely many steps. The matching has independence polynomial $(1+2x)^t(1+x)^{k-2t}$.

## Counting injections

For any $F$, the weighted independent-set count also counts injections of the $k$ rows into $k+r$ sites for which the fixed set is a vertex cover of $F$. Label $k$ distinct sites by the rows. An injection moving exactly a support $H$ has $D_r(|H|)$ possibilities. A fixed set is a vertex cover precisely when its complementary moved support is independent.

For a matching, at least one endpoint of each of its $t$ disjoint pairs must be fixed. Expand the product of the indicators
$$
{\boldsymbol 1}_{u\text{ fixed}}+{\boldsymbol 1}_{v\text{ fixed}}
-{\boldsymbol 1}_{u,v\text{ fixed}} .
$$
If $j$ pairs contribute the last term, $t+j$ row positions are forced and the rest have $(r+k-t-j)!/r!$ possible injections. There are $\binom tj 2^{t-j}$ terms with that pattern. This proves the formula.

## Uniform asymptotic and explicit error

Put $n=r+k-t$. Then $t\le n$, and after division by $2^t n!/r!$ the expression becomes
$$
S=\sum_{j=0}^t\frac{(-1/2)^j}{j!}\frac{(t)_j}{(n)_j}.
$$
For $j\le n$, $(t)_j/(n)_j$ is the probability that all $j$ distinct labels sampled without replacement from $n$ lie in a specified set of size $t$. With replacement that probability is $(t/n)^j$. Coupling the draws until their first repeated label bounds the difference by $\binom j2/n$. For $j>n$ take the truncated probability to be zero; the same upper bound is then at least one. Hence
$$
\left|S-\exp\!\left(-\frac{t}{2n}\right)\right|
\le \frac{1}{n}\sum_{j\ge0}\frac{(1/2)^j}{j!}\binom j2
=\frac{e^{1/2}}{8n}.
$$
The estimate holds for every permitted $t$ and every $r\ge1$. It gives the sharp factorial-scale completion count for this near-tight range without asymptotic assumptions on the residue choices or any uniform randomness hypothesis about actual maximizing phases.
