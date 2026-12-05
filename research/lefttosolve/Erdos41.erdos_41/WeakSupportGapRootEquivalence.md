# The unrestricted root is equivalent to a restricted-support gap for weak sets

For $A\subset\mathbb N$ let $A_N=A\cap[0,N]$, let $n_N=|A_N|$, and let $S_N$ be the sums of three distinct members of $A_N$. Call $A$ weak if it has no equality of triple sums using six distinct integers. With an inessential convention at $n_N<3$, set $R_N=|S_N|/\binom{n_N}{3}$.

The following four existence statements are equivalent.

1. An ordinary infinite $B_3$ set has $\liminf A(N)/N^{1/3}>0$ (the negation of Erdős 41).
2. An infinite weak set has the same positive lower growth and $R_N\to1/2$.
3. An infinite weak set has the same positive lower growth and $\limsup R_N<11/16$.
4. In an infinite weak set there is a fixed integer $h>0$ such that its old pairs $u,u+h$ have starting points of positive lower cubic growth, i.e. $\liminf |\{u\le N:u,u+h\in A\}|/N^{1/3}>0$.

Consequently the unrestricted root is true precisely when every weak set of positive lower cubic growth satisfies $\limsup R_N\ge11/16$. The quantitative support stability and the two-sheet lifting argument are both needed for this reduction.

## From a true set to a sharp weak set

Given a true $B_3$ set $B$, use $A=\{4b,4b+1:b\in B\}$. An equality of ordinary triples identifies the underlying triple sum of $B$ and the number of high sheets, by reduction modulo four, and then identifies the base multiset. Six distinct entries would have to use three distinct fibers on each side with complementary sheets; the high-sheet counts sum to three and cannot agree. Thus $A$ is weak. Its lower cubic growth is positive when that of $B$ is.

On $m$ complete fibers the restricted triple support has exactly $4\binom m3+2m(m-1)$ values: three distinct base entries give four possible sheet counts; a doubled base and a different base give two, since both members of the doubled fiber must be used. The uniqueness of base triples prevents overlapping values. A prefix contains at most one extra incomplete fiber, changing the support size by $O(m^2)$. Thus the ratio tends to $1/2$, establishing $1\Rightarrow2\Rightarrow3$.

## One rich direction persists across prefixes

For each large finite prefix, [WeakTripleTwinStability.md](WeakTripleTwinStability.md) gives disjoint rich unsigned directions (at least sixteen old pairs), with proportions $p_h$ of vertices covered, satisfying
\[
            1-R_N=\tfrac14\sum_h(3p_h^2-p_h^3)+O(1/n_N).
\]
As $\sum p_h\le1$, if $p=\max_h p_h$ then the main term is at most $p(3-p)/4$. At $p=1/2$ this is $5/16$. Therefore under assertion 3 there is a fixed $\delta>0$ for which every sufficiently large prefix has a direction with $p_h>1/2+\delta$. This direction is unique. Take successive vertex ranks $n,n+1$. A rich direction of a prefix remains rich in the full set, and the vertex pools of distinct globally rich directions are disjoint, by the same finite-witness proof as for finite sets. Two different dominant directions at these consecutive ranks would occupy more than $(1/2+\delta)(2n+1)>n+1$ vertices among the first $n+1$, for all sufficiently large $n$. The direction is therefore fixed from then on. Choose its positive orientation $h$. The set of its low endpoints up to $N$ has at least $p_hn_N/2$ elements since each pair fully inside the prefix furnishes one. This proves $3\Rightarrow4$.

## Converting a weak twin set to ordinary triple uniqueness

For the fixed $h$ in assertion 4 put $B=\{u:u,u+h\in A\}$. The $h$-edges are a matching and $2h$ is not an old gap, as there are infinitely many such edges. Thus different base fibers of $B$ give disjoint actual two-point fibers in $A$.

First $B$ has ordinary $B_2$ uniqueness including doubles. Distinct equal two-multisets with a common base term cancel immediately. In a nontrivial equality on disjoint supports, at least one of the two multisets has two different entries; equality $2u=2v$ is trivial. On the other side choose exactly one high sheet among the two occurrences, using both lifts if it is a double. Leave the two distinct entries on the first side low. Append the low endpoint of a fresh $h$-edge to the side that already has one high sheet and its high endpoint to the all-low side. This gives equal ordinary triple sums on six distinct entries of $A$, a contradiction.

Next, all three-multisets in $B$ that are not three copies of a single element have different sum values, except when identical. If a comparison shares a base entry, cancel it and apply $B_2$. Otherwise its two base supports are disjoint. Each side contains either three distinct bases or a double plus a different base. On both sides choose exactly one high sheet, using one low and one high for a doubled base. Both sums increase by $h$, all three entries on each side become distinct, and the two sides remain disjoint. This again violates the weak condition on $A$.

It remains to remove the fully diagonal obstructions $3a=b+c+d$, where the right multiset is not fully diagonal. For each given $a\in B$ there is at most one competing multiset by the just-proved uniqueness. If it exists, its largest entry $v$ exceeds $a$, since $a$ is its mean and its entries are not all equal. Form the directed edge $a\to v$. Every vertex has at most one forward edge. Read $B$ in increasing order and keep each vertex unless an earlier kept predecessor points to it. The selected subset $C$ contains no entire obstruction and keeps at least half of **each** prefix of $B$, charging each rejected vertex to its earlier kept predecessor. Equal diagonal triples $3a=3b$ are intrinsically trivial. Hence $C$ is an ordinary $B_3$ set of positive lower cubic growth. This proves $4\Rightarrow1$.

## A bounded-gap rank variant

The same argument applies if the weak support ratio is only tested at ranks $n_j$ with $n_{j+1}\le K n_j$ for some fixed $K\ge1$. It is enough that the upper limit on those test ranks be strictly less than
\[
           1-\frac14\frac{K}{K+1}\left(3-\frac{K}{K+1}\right).
\]
The dominant direction then covers a uniform proportion greater than $K/(K+1)$. Two distinct successive directions cannot fit disjointly in the larger prefix. Between tests, monotonicity preserves a positive fraction of the current prefix in the fixed twin base. For consecutive ranks one can instead directly use the limiting ratio one between successive ranks, obtaining the $11/16$ threshold above.

This is an equivalence of unrestricted existence problems. It supplies neither an infinite true counterexample nor a proof that no weak set with the required support behavior exists.
