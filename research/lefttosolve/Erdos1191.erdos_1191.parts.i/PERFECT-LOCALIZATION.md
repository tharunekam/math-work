# A perfect difference set with nearly full local coverage on long intervals

Write $D_{R,q}(t;X)$ for the number of multiples of $q$ in $[1,t]$ represented
as positive differences $b-a$ of marks with $R<a<b\le X$.
There is an infinite Sidon set $A\subseteq\mathbb N$ representing every positive
integer as a difference, with

\[
\liminf_{x\to\infty} A(x)\sqrt{\log x/x}=0,
\]

and integers $v_j\to\infty$ such that for every fixed $R$,

\[
\lim_{j\to\infty}\;
\min_{\lceil(4v_j)^{4/7}\rceil\le t\le\lfloor v_j^{3/4}\rfloor}
\;\min_{1\le q\le t^{1/8}}
\frac{D_{R,q}(t;\lfloor t^{7/4}\rfloor)}{\lfloor t/q\rfloor}=1.
\]

Here $t$ and $q$ are integers. In particular, arbitrarily long intervals
of this strong simultaneous local coverage are compatible with critical lower density zero.

## A block covering short differences

Singer's theorem supplies a cyclic perfect difference set $B\subseteq\mathbb Z/v\mathbb Z$
for $v=p^2+p+1$ and any prime $p$. Each nonzero residue $d$ is represented by
exactly one ordered difference. Choose a uniformly random cyclic rotation and lift its
marks to ${0,\ldots,v-1}$. For $1\le d<v$, the pair representing $d$ fails to be
a positive integer difference of size $d$ precisely when it crosses the cut. This has
probability $d/v$. If $M(u)$ counts missing integer differences in $[1,u]$, then
$\mathbb E M(u)=u(u+1)/(2v)$ for integer $1\le u<v$.
[Singer's theorem](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

Put $U=\lfloor v^{3/4}\rfloor$, let $J=\lceil\log_2 U\rceil$, and take $v$ large
enough that $2U<v$. The geometric series gives an absolute constant $C$ with

\[
\mathbb E\sum_{i=0}^{J}\frac{M(2^i)}{(2^i)^{7/8}}
\le \frac1v\sum_{i=0}^{J}(2^i)^{9/8}
\le C v^{-5/32}.
\]

Fix a rotation where the sum is at most this expectation. Rounding $t\le U$ up
to a power of two yields $M(t)\le 2^{7/8}C v^{-5/32}t^{7/8}$, simultaneously
for every positive integer $t\le U$.

## Extending a finite Sidon set

Let $F$ be the previous finite Sidon set, let $r$ be its number of positive
differences, and choose $v>\max F$. The lifted cyclic set is a Sidon set in the
integers. For each old positive difference, remove one endpoint of its unique
representation in the lifted block whenever such a representation exists. At most
$r$ marks are removed. Call the surviving block $B'$.

For a fixed removed mark $b$, all its partners at distance at most $t$ lie
in an interval of length $2t$. An integer Sidon set has at most $1+2\sqrt t$
points there, since all unordered pairs have distinct positive differences
at most $2t$. The deletion therefore removes at most $r(1+2\sqrt t)$ further
differences up to $t$.

The union $F\cup(3v+B')$ is Sidon. Internal positive differences of the two
pieces are disjoint by deletion and are less than $v$. Cross differences
exceed $2v$. Equality between two distinct cross differences would produce
a nonzero difference represented in both pieces.

For $t\ge(4v)^{4/7}$, all new marks are at most $t^{7/4}$. If $q\le t^{1/8}$,
then $\lfloor t/q\rfloor\ge t^{7/8}-1$. The number of missing multiples is bounded
above by the number of missing differences just estimated. Uniformly on the claimed
interval the fraction missing is at most

\[
\frac{2^{7/8}C v^{-5/32}t^{7/8}+r(1+2\sqrt t)}{t^{7/8}-1}.
\]

With $F$ fixed this tends to zero as $v\to\infty$.

## The infinite construction

Begin with $F=\{1\}$. At stage $j$, first take the least unrepresented
positive difference $d$ and append $Y,Y+d$ for $Y>2\max F+2d$.
The new pair realizes $d$, which is distinct from all old differences.
Its cross differences exceed $d$ and the old differences. Equality of two
cross differences from different new endpoints would represent $d$ in the old
set. This intermediate extension is Sidon.

With the extended prefix as $F$, choose a sufficiently large Singer parameter $v_j$.
Require the missing fraction above to be at most $1/j$ throughout the indicated
interval and require

\[
|F|\sqrt{\log(3v_j-1)/(3v_j-1)}<1/j.
\]

Append the block $3v_j+B'$. The increasing union is an infinite Sidon set.
Every fixed positive difference is eventually represented since the least missing
difference strictly increases at each stage. At $x=3v_j-1$ the final counting
function is exactly $|F|$, giving the stated zero liminf. Every block eventually
lies beyond any fixed $R$, and every short difference certified by that block
survives with its original endpoints.

This controls a sequence of intervals with endpoint ratio tending to infinity.
The construction leaves gaps in the scales between these intervals. A hypothesis
of coverage for every sufficiently large scale retains information absent here.
