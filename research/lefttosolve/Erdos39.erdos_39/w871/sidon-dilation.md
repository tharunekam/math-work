# Extending a finite Sidon prefix by an affine image of a modular block

Let $A\subseteq[0,M]\cap\mathbb Z$ be Sidon. Let $D$ be its set of positive differences
and let $B\subseteq\mathbb F_p$ be a nonempty Sidon block of size $m$, where $p$ is
prime. Here the modular Sidon hypothesis means that the ordered differences of distinct
elements are all distinct. An integer set is Sidon precisely when its positive
differences are all distinct. Indeed, an equality of differences rearranges into an
equality of two pair sums and conversely, with the trivial equalities removed.

For uniformly distributed $u\in\mathbb F_p^\times$ and $v\in\mathbb F_p$,
let $C_{u,v}$ consist of the integer representatives in $[0,p-1]$ of $uB+v$.
The lifts are themselves Sidon because an equality of their differences also holds
modulo $p$. Draw an edge between two distinct elements of the lift if their positive
integer difference belongs to $D$. The exact mean number of edges is

$$
E=\frac{m(m-1)}{p(p-1)}
       \sum_{d\in D,\ d<p}(p-d).
$$

To see this, fix an unordered pair of source elements and order it once. Its ordered
image ranges exactly once over the $p(p-1)$ possible pairs of distinct field elements.
There are $2(p-d)$ ordered pairs whose integer representatives differ in absolute
value by $d$, for $1\leq d<p$. Sum these probabilities over $D$ and over the
source pairs.

Write $h=\lfloor E\rfloor$. There is a lift with at most $h$ edges. In this
lift we can retain a block $S$ of size at least

$$
\max\left\{m-h,\;
  \left\lceil\frac{m^2}{m+2h}\right\rceil\right\}
$$

whose positive differences avoid $D$. Deleting one endpoint per edge gives the first
bound. For the second, choose a uniform random vertex ordering and keep each vertex
that occurs before all its neighbors. The result is independent and its expected size
is $\sum_x 1/(1+\deg x)\geq m^2/(m+2h)$ by Cauchy–Schwarz.

For $L=M+\max(M,p-1)+1$, the set $A\cup(L+S)$ is Sidon. Each cross-difference
is at least $L-M>\max(M,p-1)$ and hence exceeds every within-block difference.
Equality of two distinct cross-differences would give equal nonzero differences of
the two blocks up to a simultaneous reversal of orientation. The construction of $S$
rules this out.

The distinction between integer and modular differences matters even for tiny blocks.
In $\mathbb F_{13}$, the ordered differences of $\{0,1,3,9\}$ fill all twelve
nonzero residues. Requiring avoidance of every *signed modular* difference of that old
block would allow at most one new point. Using the old block as ordinary integers, an
affine lift of the same four-point block can retain three points.

## Scale calculation

If $k=|A|$, then $|D|=k(k-1)/2$. For $m\asymp\sqrt p$ the mean is
$O(k^2)$. The resulting uniform lower bound has order at least
$m^2/(m+k^2)$. To guarantee a fixed positive fraction of a square-root-size new
block by this estimate, it is sufficient that $p\gg k^4$.
If the new block is placed on a scale comparable with $p$ and the previous prefix
has $k\asymp p^\alpha$ points, the estimate guarantees order
$p^{1-2\alpha}$ for $\alpha>1/4$. This pays for another block of comparable
cardinality only up to $\alpha=1/3$ using the cardinality bound on $D$ alone.
This is a limitation of this estimate. It gives neither an upper bound on surviving
sets nor the uniform $N^{1/2-\epsilon}$ counting estimate asked in Erdős 39.

## Finite verification

Run `python sidon-dilation.py`. Python's standard library suffices. The script
enumerates every affine map in each example, uses exact rational arithmetic to check
the edge expectation, computes the largest independent subset of each small lift,
and tests that the selected extension has distinct integer differences.
