# Arbitrarily slow local comparison windows for Erdős 39

Fix any positive integer schedule $H(n)\to\infty$, however slowly. One can choose sparse dyadic exponents $a_n$ in advance so that the Erdős 39 assertion is equivalent to the following finite packing problem. Blocks are needed only at the scales $a_n$. At the $n$th block, one checks conflicts against fewer than or equal to $H(n)$ previous blocks. Earlier blocks need no conflict test.

More precisely, there must be a sequence $\delta_n\ge0$ tending to zero such that for every finite cutoff $N$ one can choose sets $C_0,\ldots,C_N$ with these properties.

1. $C_n$ is Sidon and lies in the integer interval $[2^{a_n},2^{a_n+1})$.
2. Form a graph on $C_n$. Join two different marks when their positive difference occurs within some earlier $C_i$ with $n-h_n<i<n$, where the explicit comparison width $h_n\le H(n)$ is defined below. The graph has an independent subset of at least $2^{(1/2-\delta_n)a_n}$ marks.

The loss sequence is common to all cutoffs. The statement does not require compatible choices of $C_n$ for different cutoffs. The local independent subsets may be chosen separately after the raw family is constructed. The construction of successful finite families with this uniform loss remains open.

## Choosing the exponents

Put $h_n=\min(\lfloor\sqrt{n+1}\rfloor,\inf_{k\ge n}H(k))$, $a_0=1$, and
$$
a_{n+1}=\left\lceil\left(1+\frac2{h_n}\right)a_n\right\rceil .
$$
The positive integers $h_n$ are nondecreasing and tend to infinity. Also $a_n\ge n+1$, so $a_{n+1}/a_n\to1$ while $a_{n+1}-a_n\to\infty$. For $n\ge1$ we have $h_n\le n$. Whenever $i\le n-h_n$, monotonicity and Bernoulli's inequality give
$$
a_n\ge(1+2/h_n)^{h_n}a_i\ge3a_i .
$$
Thus an untested block has diameter less than $2^{a_n/3}$. The number of indices actually tested is at most $h_n-1$. The tail infimum also gives $h_n\le H(a_n)$, so a divergent budget indexed by the actual dyadic exponent is available as well. For a nondecreasing specified $H$, only its value at $n$ is needed to compute $h_n$.

For example, $H(n)=\lceil\log_2\log_2(n+4)\rceil$ suffices if the finite packing condition can be proved for its resulting anchors. A constant width cannot give this particular uniform diameter separation: for fixed $K$ and any exponents with $a_{n+1}/a_n\to1$, one has $a_{n-K}/a_n\to1$.

## Necessity

Suppose the catalog assertion holds. The rank-transfer argument yields one family of Sidon blocks at every dyadic exponent $j$ with mutually disjoint positive differences and cardinality at least $2^{(1/2-o(1))j}$. In detail, assign disjoint consecutive ranks from the assumed infinite positive Sidon sequence, with quota $\lfloor A(2^j)/((j+1)(j+2))\rfloor$. The sum of those quotas through $j$ is at most $A(2^j)$ by telescoping. Translate each nonempty group to start at $2^j$ and use a singleton for zero quotas. Since every positive source difference identifies both endpoints, distinct rank groups have disjoint difference sets. Polynomial division and rounding preserve the lower exponent. Restricting to $j=a_n$ supplies raw blocks whose conflict graphs have no edges. Adjusting finitely many initial $\delta_n$ gives the stated uniform criterion. [Rank transfer and the registered parent](block-equivalence.md)

## Sufficiency

For a fixed cutoff choose each independent subset $I_n\subseteq C_n$ of the promised size $m_n$. Every positive difference within $I_n$ has exactly one representing pair, by Sidonicity. For each difference at most $\lfloor m_n/2\rfloor$ remove the upper endpoint of its pair if it occurs. This removes at most $\lfloor m_n/2\rfloor$ marks. The surviving block $B_n$ has size at least $m_n/2$, with all positive differences greater than $\lfloor m_n/2\rfloor$.

Uniformly for sufficiently large $n$, the assumed lower bound on $m_n$ gives $\lfloor m_n/2\rfloor\ge 2^{a_n/3}$. Thus no surviving difference can come from an untested earlier block. No surviving difference occurs within a tested earlier block either, by independence in the graph built from the raw sets. Set the finitely many initial blocks before this uniform threshold to singletons. The resulting finite family separates positive differences across every pair of scales and keeps the required asymptotic lower exponent.

At each coordinate there are only finitely many possible subsets. Form the tree of finite block families satisfying the just-obtained size, location, Sidon, and full separation conditions, using singleton initial blocks and the same explicit lower size bounds thereafter. These conditions persist on restriction to a shorter prefix. The tree has nodes at every depth, so finite branching gives an infinite path. Write $B_n$ for the resulting **one** family.

Use the registered code $E$ that recovers the original sum and unordered dyadic labels from an encoded pair sum. Its size envelope $u(j)$ satisfies $1\le E(x)\le2^j u(j)$ on $[2^j,2^{j+1})$ with $\log_2\max(1,u(j))=o(j)$. One may replace $u$ by its nondecreasing running maximum, since a finite initial maximum and a tail bound $2^{\varepsilon j}$ give the same subexponential rate. The code is injective by comparing $E(x)+E(x)$ and $E(y)+E(y)$. Hence $A=\bigcup_n E(B_n)$ is Sidon: matching encoded sums recover the same labels and original sum. A single-label equality uses the block Sidon property. With two distinct labels, a different decomposition would yield the same positive difference within the two differently labeled blocks. [Canonical coding theorem](https://github.com/lefttosolve2/open-math-agents/blob/1a2df0ad7cafa9b1c04c903310e3f1a9ddf0e6c1/proofs/Erdos39.erdos_39.R2.H2.lean)

Put $U_n=2^{a_n}u(a_n)$ using the positive monotone envelope. For large $X$ choose $n$ with $U_n\le X<U_{n+1}$. Then $A(X)\ge |B_n|\ge2^{(1/2-o(1))a_n}$, while $\log_2 X\le (1+o(1))a_{n+1}=(1+o(1))a_n$. Therefore for every $\varepsilon>0$ the same $A$ satisfies $A(X)\ge X^{1/2-\varepsilon}$ eventually, which implies the catalog bound. Composed with the existing W871 equivalence, this also proves the exact arbitrary-envelope parent R2.H1. This reasoning leaves the fixed-polynomial-envelope child as a separate stronger sufficient condition.

## Two ways to certify the local graph condition

For a local graph on $m$ candidate marks with $e$ edges, a proper coloring with $q$ colors gives an independent class of size at least $m/q$. Independently, random vertex ordering gives an independent set of size at least $m^2/(m+2e)$ by keeping each vertex preceding all its neighbors and applying Cauchy–Schwarz. Thus for raw blocks of lower size $2^{(1/2-o(1))a_n}$, either $q=2^{o(a_n)}$ or average degree $2e/m\le2^{o(a_n)}$ is sufficient when the rates hold uniformly over the finite cutoffs. The coloring test can handle dense graphs. The degree test uses only the number of distinct conflicting pairs within the current block and entails no bound on the chromatic number of the whole graph.
