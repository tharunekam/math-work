# Optimal leading entropy for phase tests of ordinary six-vertex defects

Let $E\subset[t,t+L]\cap\mathbb Z$ be $B_3$ of size $n$. Take physical tolerance $0<w\le L$, modulus $M\ge1$, phase tolerance $0<\epsilon<1/2$ and arbitrary real frequencies $\alpha_1,\ldots,\alpha_k$. Write
\[
 B_0=3\lfloor3L/w\rfloor+1,\quad m=\lceil3/\epsilon\rceil,\quad
 Q=B_0 M m^k,\qquad U(Q)=5\max\{12,(84Q)^{1/3}\}.
\]
Apart from at most $U(Q)$ old references $a$, there is an excluded integer $y=a+d$ with
\[
       0<|d|\le w,\quad M\mid d,\quad \|\alpha_i d\|\le\epsilon
\]
and an exact representation $y=p_1+p_2+p_3-q_1-q_2$ in five distinct old vertices different from $a$. In particular this holds for $1-o(1)$ of all references whenever $Q=o(n^3)$. It does not require the number of phase cells by itself to be below $n$. The stronger matching and physical separation bounds at a fixed output under their stated hypotheses are in [CubicModulusFiveWitnesses.md](CubicModulusFiveWitnesses.md).

If $r\ge1$ is an integer, apart from at most $20r U(Q)$ references there are at least $r$ pairwise disjoint five-element supporting sets of this form at the given reference. Their output sites are allowed to differ.

## An elementary finite group bound

Let $A$ be a subset of an arbitrary finite abelian group of order $Q$, with no equal triple sums in six distinct elements. Put $b=|A|$. Then
\[
                         \binom b3\le7Q+b^2/2 .
\]
The finite-interval weak $B_k$ literature includes [Timmons, *Upper and lower bounds on $B_k^+$-sets*](https://arxiv.org/abs/1306.4941) and [*An Upper Bound for Weak $B_k$-Sets*](https://doi.org/10.1137/18M1189439). The following direct argument works without a torsion restriction.

For one fixed triple sum, consider three-element subsets of distinct vertices giving that sum. Any two such edges intersect, by hypothesis. They meet in at most one vertex unless identical, by cancellation. If they share no common vertex, fix one edge. Each of its three vertices is absent from some other edge, so at most three edges pass through that vertex: they must meet that other edge, and at most one can use each of its three vertices. Counting neighbors of the fixed edge gives at most $1+3(3-1)=7$ edges.

For a pair sum $s$, let $r(s)$ count its unordered pairs of distinct vertices. Pairs of the same sum are disjoint. Distinct sums $s,t$ with $r(s),r(t)\ge5$ cannot have intersecting pair supports. Otherwise $s=x+b,\ t=x+c$ at a shared vertex, $b\ne c$. Choose a pair $P$ for $s$ outside $\{b,c\}$, and choose a pair $R$ for $t$ avoiding $P\cup\{b,c\}$, possible using disjointness in each class. Now $\sum P+c=\sum R+b$ has six distinct vertices. Thus $\sum_{s:r(s)\ge5} r(s)\le b/2$.

Every triple sum represented at least eight times has a common central vertex $a$, and removing that vertex leaves a pair class $s$ with $r(s)\ge8$. All such triples together number at most $\sum_{a\in A}\sum_{s:r(s)\ge5}r(s)\le b^2/2$. The remaining sum values account for at most $7Q$, proving the bound. In particular $b\le\max\{12,(84Q)^{1/3}\}$, since for $b\ge12$ the inequality forces $b^3/2\le b^3-6b^2+2b\le42Q$.

## Rounding while preserving genuine integer witnesses

Map each old vertex $a$ into the group
\[
 G=(\mathbb Z/B_0)\times(\mathbb Z/M)\times(\mathbb Z/m)^k
\]
using first coordinate $\lfloor3(a-t)/w\rfloor$, second coordinate $a\bmod M$, and phase coordinate $\lfloor m\{\alpha_i a\}\rfloor$. This map need not be a homomorphism. An equality of two triple sums in the rounded group implies the physical bin sums agree as integers because their full range is shorter than $B_0$. The true physical discrepancy then has magnitude less than $w$. The true congruence is exact. Each phase discrepancy modulo one is less than $3/m$ by the fractional remainders.

Consider the old vertices lacking an admissible witness. If six of them shared a single image, splitting them into two triples would give a prohibited rounded equality. If six distinct images in their image set gave such an equality, choose one old preimage per image to reach the same conclusion. Indeed any actual equality of ordinary triple sums is impossible on six distinct old vertices by $B_3$. The nonzero ordinary defect makes an admissible witness at any one of the six chosen references, with the signs arranged as necessary. Its output cannot belong to $E$ because its five old inputs are distinct. Thus each bad fiber has at most five elements and the bad image set satisfies the weak group bound. This gives $U(Q)$.

For the multiple-support assertion, let $B$ be the references with fewer than $r$ disjoint five-input supports, across all qualifying output sites. For each $a\in B$, the union $F_a$ of a maximal matching has at most $5r$ vertices, excludes $a$, and meets every possible witness support for that reference. Select vertices of $B$ independently with probability $1/(10r)$. Keep each selected $a$ only if no member of $F_a$ was selected. The retention probability is at least $(1/(10r))(1-5r/(10r))=1/(20r)$ by the union bound. The resulting subset has no witness with all six old entries inside it. Applied to this subset the preceding bad-fiber bound gives cardinality at most $U(Q)$. Taking expectation proves $|B|\le20r U(Q)$.

## The leading phase cost

Take cubic clouds $L\asymp n^3$, $w$ a fixed positive fraction of $L$, $M=1$, and $\epsilon=\epsilon_n\to0$. If
\[
                     k\log(1/\epsilon)\le(3-\delta)\log n
\]
for fixed $\delta>0$, then $Q=o(n^3)$ and almost every old reference supports such a proper ordinary near-defect. The term $k\log 3+O(k\epsilon)$ is $o(\log n)$ in this regime.

Conversely there exist $k$ phases eliminating **every** nonzero integer defect of magnitude at most $w$ as soon as $(2\lfloor w\rfloor)(2\epsilon)^k<1$. Choose independent uniform circle frequencies: for any one nonzero integer the probability of meeting all its phase tests is $(2\epsilon)^k$. Sum over the candidate integers. In particular $k\log(1/\epsilon)\ge(3+\delta)\log n$ suffices asymptotically when $\epsilon\to0$. This proves leading constant $3$ in the phase-information threshold at shrinking tolerance. It measures the ability of additive tests to isolate integer zero among real six-vertex defects and does not yield an unperturbed collision.
