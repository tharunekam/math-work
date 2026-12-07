# A sharp growing number of colors for every large target

Failure of Erdős 41 is equivalent to existence of an ordinary B₃ set with the representation property below for some fixed order $h\ge7$. In the forward direction one can use any sufficiently large fixed $h$. The partition may depend on $h$.

There are constants $d,c,C,\eta>0$, with $0<d<1$, and disjoint subsets $B_{u,j}$ of the single B₃ set, indexed by roles $1\le u\le h$ and labels $j\ge1$. Put
$$
 Q(m)=\left\lfloor \eta m^{1/3-1/h}(\log m)^{-1/h}\right\rfloor .
$$
For every sufficiently large integer $m$ and **every** word $(j_1,\ldots,j_h)\in[1,Q(m)]^h$, the number of ordered representations
$$
 m=x_1+\cdots+x_h,\qquad x_u\in B_{u,j_u}\cap[dm,m]
$$
lies between $c\log m$ and $C\log m$. At least $c\log m$ are pairwise disjoint in their sites, decreasing $c$ if necessary. The constants and the target threshold are independent of the word. A single labeling works at every target. In particular the number of label words supported at $m$ has order $m^{h/3-1}/\log m$.

The growth exponent and logarithmic factor in $Q$ are both forced at this multiplicity. Each ordered representation counts towards at most one word. An ordinary B₃ set has $O(m^{1/3})$ sites through $m$ by counting its unordered triple sums. After choosing $h-3$ sites freely there are at most six ways to complete an ordered triple, so $O_h(m^{h/3-1})$ bounds the total representations. Conversely the stated lower bound summed over all words gives $r_{h,B}(m)\gg m^{h/3-1}$. Summing over $X/2\le m\le X$ gives $|B\cap[0,X]|^h\gg X^{h/3}$ and hence a bounded-cubic enumeration. The converse uses only the lower count. It also follows from having the same estimates just for the constant words: each of the first $Q(X/2)$ disjoint label classes then needs $\gg (X\log X)^{1/h}$ sites through $X$.

## Constructing the labeling

Start with a bounded-cubic counterexample. The [aperiodic basis and fixed-color theorem](UniformHighOrderRepresentation.md) gives a tagged ordinary B₃ row and $h$ disjoint deterministic role classes such that for every large $m$ there are $\asymp n^{h-3}$ representations with site $u$ in role $u$, all sites in $[dm,m]$, where $n=m^{1/3}$. Use the family of all such representations. Its members are distinct as unordered supports because each role is unique and the role of every site is fixed. The interval contains $O(n)$ ambient sites. Given $t<h$ prescribed sites in specified roles, the number of completions is
$$
 O_h\big(n^{\max(h-t-3,0)}\big).
$$
If at least three roles remain, fix all except three and use the B₃ condition. For one or two roles remaining, pad with a fixed common site to invoke triple uniqueness. The same argument bounds by $O(n^{\max(k-3,0)})$ the number of $k$-role representations of any residual sum in the same physical interval.

At a site $x$ choose an integer label uniformly and independently in $[1,K(x)]$ with $K(x)$ eventually given by
$$
 \max\{1,\lfloor \kappa x^{1/3-1/h}(\log x)^{-1/h}\rfloor\}.
$$
Take $K=1$ initially, and take $\kappa>0$ sufficiently small. One can choose $\eta>0$ such that $Q(m)\le K(x)$ everywhere on $[dm,m]$ for all large $m$. Throughout this interval every requested label at a site has probability between fixed multiples of
$$
 p=\kappa^{-1} n^{3/h-1}(\log m)^{1/h}.
$$
These multiples may be chosen independently of $\kappa$ once $m$ is sufficiently large. For any fixed target and word, a site has a single success indicator, namely whether its label matches the request for its deterministic role. These indicators are independent. This point allows ordinary Janson inequalities despite the mutually exclusive colors at an individual site.

Let $X$ be the number of successful full representations, and let $\mu=\mathbb E X$. Uniformly in words, $c_0\kappa^{-h}\log m\le\mu\le C_0\kappa^{-h}\log m$. For one representation, condition on its sites succeeding. For an overlapping different representation with $k$ new sites, choose the shared roles and use the completion bound. The conditional expected number of such neighbors, for each $1\le k<h$, is
$$
 O_h\big(n^{\max(k-3,0)}p^k\big)
 =O_{h,\kappa}(n^{-\epsilon}\log m),\qquad
 \epsilon=\min(3/h,1-3/h)>0 .
$$
Sum over the finitely many choices of shared roles. The dependency sum in Janson's lower-tail inequality is $o(\mu)$, uniformly in the word. Thus $\mathbb P(X<\mu/2)\le\exp(-c_1\mu)$ for all large targets with an absolute $c_1>0$. There are at most $Q(m)^h\le m^{h/3}$ words for large $m$. Choose $\kappa$ so that the preceding probability is at most $m^{-h/3-3}$. Summing over targets and words proves the lower count almost surely.

## Uniform degrees and the upper count

For every $k<h$, role subset, word on it, and residual target $0\le t\le m$, count successful $k$-site representations of $t$ using only the same interval $[dm,m]$. Their expectation is $O_{h,\kappa}(n^{-\epsilon}\log m)$ by the identical completion estimate, now without conditioning. The expected number of unordered matchings of size $s$ is at most this expectation to the power $s$ divided by $s!$, by site independence on disjoint representations. Take a fixed $s$ large enough that the bound is summable even after accounting for all residual targets, all words and all $m$. There are only polynomially many choices per target. Almost surely, eventually all these lower-order families have matching number less than $s$.

The total number of representations in each lower-order family is then bounded by a constant independent of $m,t$, and the labels. Induct on $k$, starting with the empty residual representation. The union of the sites in a maximal matching hits every edge and has at most $ks$ sites. Fixing one of these sites reduces to a family of the preceding order with the same interval and a new residual sum, whose size is bounded by induction. In particular every full family has maximum site degree $O_h(1)$, with the fixed model constants understood. Its lower count of order $\log m$ therefore gives a disjoint subfamily of that order by greedy selection.

For the matching upper bound, the expected number of disjoint full matchings of size $v$ is at most $\mu^v/v!$. With $v=\lceil A\log m\rceil$ and $A$ sufficiently large, $(e\mu/v)^v$ is summable over targets and words. Almost surely every full matching has size $O(\log m)$. The sites in a maximal matching meet every full representation. Multiplying by the uniform degree bound gives $X=O(\log m)$.

## Sizes of the individual label classes

Put $B_j=\bigcup_{u=1}^h B_{u,j}$. Uniformly for all sufficiently large $X$ and $j\le Q(X/2)$,
$$
 |B_j\cap[0,X]|\asymp (X\log X)^{1/h}.
$$
For the lower bound apply the constant word $j$ throughout the integers $[X/2,X]$ and count all tuples through $X$. For the upper bound the expected number of sites of any label through $X$ is at most $\sum_{b\in B,\,b\le X}1/K(b)$. Dyadic summation using $B(T)=O(T^{1/3})$ gives $O((X\log X)^{1/h})$. Chernoff's bound is summable over dyadic $X$ and every active label, since there are polynomially many labels there. Interpolate by monotonicity. Thus the disjoint label classes are themselves thin asymptotic bases, with simultaneous guarantees for the growing family of mixed words. The logarithmic representation estimates above concern distinct sites comparable to the target and with the specified roles.

Erdős and Tetali proved existence in the integers of asymptotic bases with a logarithmic number of distinct-term representations at each target. Here the additional assertions are the globally B₃ union, uniformly growing number of simultaneous words, their site-disjoint multiplicity and the reverse implication to Erdős 41. [Erdős and Tetali, *Representations of integers as the sum of k terms*, 1990](https://doi.org/10.1002/rsa.3240010302).
