# Linear many collision supports suffice for a positive-density B₃ subsequence

Let $a_1<a_2<\cdots$ be nonnegative integers. A **collision support** is a set of distinct ranks $e$ for which there are nonzero coefficients $c_i\in\{-3,-2,-1,1,2,3\}$ with
$$
  1\le\sum_{c_i>0}c_i=\sum_{c_i<0}(-c_i)\le3,
  \qquad \sum_{i\in e}c_i a_i=0.
$$
Let $e(n)$ count distinct such supports contained in $[1,n]$, once per support. A single relation can have many ordered or padded presentations. They contribute one support after the common terms have been cancelled.

**Theorem.** If $C=\limsup_{n\to\infty}e(n)/n<\infty$, there is an ordinary B₃ subsequence whose ranks have lower natural density at least
$$
  \alpha(C)=\max_{0\le p\le1}(p-Cp^2)
  =\begin{cases}1-C&0\le C\le1/2,\\1/(4C)&C\ge1/2.\end{cases}
$$
In particular, the unrestricted Erdős 41 statement is equivalent to the following assertion. For **every** strictly increasing nonnegative integer row with $a_i\le Di^3$ for some finite $D$, the upper limit of $e(n)/n$ is infinite. This includes rows with repeated pair sums. It places no bound on how many times a particular early site participates in a collision.

[RandomPrefixThinning.md](RandomPrefixThinning.md) handles a prescribed prefix and a B₃ tail through a bounded-degree residual system. Here the original row can contain arbitrary types of triple collisions, and individual vertex degrees can grow linearly.

## The ordered hypergraph alteration

The argument works for any hypergraph on the positive integers whose edges have sizes $2,\dots,H$. For each $h$ assume that any fixed set of $h-1$ vertices extends to at most $B_h$ distinct $h$-edges, uniformly over the vertices. Assume that its first $n$ vertices span $e(n)=O(n)$ edges. Fix $0<p<1$ and select every positive integer independently with probability $p$, giving a random set $S$.

Choose $0<\delta<1/(H-1)$. At a given prefix length $n$, call a vertex high if its degree **inside that prefix** exceeds $n^{1-\delta}$. There are $O(n^\delta)$ high vertices by summing incidences. Write $H_n$ for the number of high vertices. Each $h$-edge with at most one low vertex contains an $(h-1)$-subset of the high set. Consequently the number of edges having at most one low vertex is
$$
  \sum_{h=2}^H B_h\binom{H_n}{h-1}=o(n)
$$
as an upper bound. This count includes all-high edges and allows overcounting.

For each remaining edge $f$, let $I_f$ indicate that all its low vertices are selected, ignoring its high vertices. At least two independent vertices must be selected, so $Y_n=\sum I_f$ has expectation at most $p^2 e(n)$. Indicators with disjoint low vertex sets are independent, regardless of any shared high vertices. A given edge meets at most $H n^{1-\delta}$ edges at low vertices, counting itself. Bounding individual covariances by one gives
$$
  \operatorname{Var}(Y_n)\le H e(n)n^{1-\delta}=O(n^{2-\delta}).
$$
Thus for every fixed $\epsilon>0$, the probability that $Y_n>p^2e(n)+\epsilon n$ is $O_\epsilon(n^{-\delta})$.

Fix $b>1$ and put $n_k=\lceil b^k\rceil$. The last probability is summable in $k$. The probability that $|S\cap[1,n_k]|< (p-\epsilon)n_k$ is likewise summable, by the binomial variance bound. Borel–Cantelli, applied for countably many positive $\epsilon$ tending to zero, gives almost surely along this grid
$$
  |S\cap[1,n_k]|\ge(p-o(1))n_k,\qquad
  \#\{f\subseteq S\cap[1,n_k]:f\text{ is an edge}\}
       \le p^2e(n_k)+o(n_k).
$$
Only the high/low split used to prove these estimates changes with the prefix.

Form a single set $T$ by deleting the largest vertex of every edge fully contained in $S$. Every edge in $S$ loses a vertex. A deletion in $[1,n]$ can only have been caused by an edge wholly inside $[1,n]$. The resulting set is independent, and its lower density along the grid is at least $p-Cp^2$. Monotonicity of prefix counts interpolates to arbitrary $n$ with factor $1/b$ whenever this bound is positive. Use the grids $b=1+1/j$ for every positive integer $j$ on the same probability-one event. Letting $j$ grow gives $\underline d(T)\ge p-Cp^2$. The cases $p=0,1$ are deterministic. Optimizing over $p$ proves the displayed bound. This proof does not assume bounded vertex degree or independence of overlapping collision events.

## A finite version for compactness arguments

For a finite row, assume $e(n)\le C_0n$ in every prefix, with integer $C_0\ge1$, and let $B=6^6$. Set $Q=8C_0$ and $p=1/Q$. Choose $k_0$ so that $2^{k_0}>2048C_0Q^2$ and $2^{7k_0}\ge40B(6C_0)^5Q$. Test only the cutoffs $n=2^{12k}$ with $k\ge k_0$ that fit in the row. Define high degree as greater than $n/2^k$. At most $6C_0 2^k$ vertices are high. The number of exceptional edges is at most $5B(6C_0 2^k)^5\le pn/8$.

At each cutoff the probability of selecting fewer than $7pn/8$ sites is at most $64Q/n$. The probability that the other activated edge count exceeds $p^2C_0n+pn/8$ is at most $384C_0Q^2 2^{-k}$ by the variance computation. Summing these bounds over all tested cutoffs gives less than one by the choice of $k_0$. Hence a **single** selection works at every tested cutoff. At most $pn/8+pn/8+p^2C_0 n\le3pn/8$ sites are deleted there, leaving at least $pn/2$. Monotonicity gives at least $n/(8192Q)$ retained ranks at every later prefix of the finite row, using the preceding tested cutoff. This argument uses only finite counting and a finite union bound. For a fixed infinite row, independent selections satisfying the same prefix quotas form a finitely branching tree. Arbitrarily long feasible selections give an infinite path. The same compactness argument handles varying finite rows when they obey common finite site deadlines, by including their site values in the tree. The explicit finite estimate trades the asymptotic density constant for elementary rational bounds.

## Applying the degree bound to integer triples

Every forbidden support has size at most six. Fix $h-1$ distinct ranks and order them in any fixed way. For any of the at most $6^h$ choices of their coefficients and the nonzero coefficient on a new site, the missing site value is determined by a linear equation. Strict increase makes its rank unique if the value occurs. Thus $B_h=6^h$ suffices, including for relations with repeated positive or negative summands. An independent row has the ordinary B₃ property: cancelling the common terms in an unequal pair of triple multisets would leave one of the forbidden supports. Conversely, any relation above can be padded equally on both sides to yield a nontrivial triple collision in a nonempty row.

If $a_i\le D i^3$ and the retained rank set has lower density $\alpha>0$, its $k$th rank $r_k$ satisfies $\limsup r_k/k\le1/\alpha$. Thus $\limsup a_{r_k}/k^3\le D/\alpha^3$. A finite increase in the cubic multiplier covers all early indices. The retained ordinary B₃ row would be a counterexample to the original liminf statement. In the opposite direction a bounded-cubic B₃ counterexample has $e(n)=0$ for every $n$. The existing pinned finite-deadline equivalence supplies the connection between the original liminf and bounded cubic enumeration.

A quantitative consequence follows from any proved lower cubic price $P$ for ordinary B₃ rows. If $\limsup_i a_i/i^3\le D$, then $D\ge P\alpha(C)^3$. For example, using the finite-smoothing coefficient $P=51/50$ in [ClampedCubicWindows.md](ClampedCubicWindows.md), any row with $a_i\le i^3$ has $\limsup e(n)/n\ge1-(50/51)^{1/3}$. For $C\le1/2$ this follows by substituting $\alpha(C)=1-C$. For $C>1/2$ the displayed lower bound already holds. The arbitrary-$D$ equivalence itself uses no numerical price result.

Equivalently, the exact root holds if and only if for every pair of natural budgets $D,C$ there is a finite length $n$ at which no increasing row obeys both $a_i\le Di^3$ and $e(i)\le Ci$ at **every** prefix $i\le n$. The two constraints are inherited under restriction. With the deadlines each level is finite, so feasibility at all levels gives an infinite row with the same two budgets by König's lemma. This finite formulation counts primitive supports after cancellation and can be tested by a finite computation at specified $D,C,n$.

## Sixth-moment formulation

Write $F_n(t)=\sum_{i=1}^n\exp(2\pi \mathrm i a_i t)$. Orthogonality shows that $E_3(n)=\int_0^1|F_n(t)|^6\,dt$ counts ordered pairs of ordered triples having equal sums. The contribution from pairs having identical multisets is exactly
$
 T_3(n)=36\binom n3+9n(n-1)+n=6n^3-9n^2+4n .
$
The three terms distinguish three different sites, one site used twice, and one site used three times.

For each primitive support choose one coefficient assignment witnessing it. Place the positive and negative parts on opposite sides, pad both with the same site to three positions, and sort each triple. This gives two distinct ordered pairs by exchanging the sides. Cancelling common multiplicities recovers the support, so different supports give disjoint pairs. Consequently $2e(n)\le E_3(n)-T_3(n)$ for every nonempty prefix.

Erdős 41 is therefore equivalent to the following assertion about a single Fourier moment: for **every** increasing nonnegative integer row satisfying $a_i\le Di^3$ for some fixed $D$,
$
 \limsup_{n\to\infty}\frac{\int_0^1 |F_n(t)|^6\,dt-(6n^3-9n^2+4n)}{n}=+\infty .
$
A failure of this assertion gives linear many primitive supports and hence a bounded-cubic ordinary B₃ subsequence. A counterexample to Erdős 41 itself has identically zero excess. It suffices equivalently to quantify over bounded-cubic Sidon rows: ordinary B₃ implies Sidon by padding, and the same extraction applies in this restricted class.

For a Sidon row any nontrivial pair of triples is already disjoint, since cancellation of a common entry would give a nontrivial equality between two pair sums. Thus every support permits at most $6^6$ signed assignments and at most $36$ ordered pairs of triples per assignment. On Sidon rows one has the pointwise comparison
$
  2e(n)\ \le\ E_3(n)-T_3(n)\ \le\ 36\cdot6^6 e(n).
$
For general rows the upper comparison does not follow by this argument, since padding can introduce sites outside the primitive support. The Fourier equivalence above only needs the lower comparison.

## Removing the contribution of padded pair collisions

For every finite row the primitive support count has a two-sided spectral comparison. Let $E_2=\int_0^1 |F_n(t)|^4\,dt$, $T_2=2n^2-n$, and $G_3=\int_0^1 F_n(t)^2\overline{F_n(2t)}\,dt$. Write $P_4$ for the number of unordered equalities between two distinct unordered pairs with four distinct sites, and $P_3$ for those with a repeated site. Pair-sum collisions are disjoint, so $P_3$ counts three-term progressions with distinct sites, once per progression. Directly $E_2-T_2=8P_4+4P_3$ and $G_3=n+2P_3$.

Write $W_3$ for the number of **ordered** nontrivial triple-sum equalities whose two sides have no site in common. A nontrivial equality with a common site has exactly one common entry counted with multiplicity. Cancelling it gives a unique pair-sum collision and its padding site. A four-site pair collision has $72(n-4)+4\cdot36=72(n-2)$ ordered padded presentations. A three-site pair collision has $36(n-3)+12+2\cdot18=36n-60$. Indeed, padding its doubled site makes one triple constant; padding either of its other two sites gives two triples with a repetition. Therefore, writing the formula in integers even for the empty prefix,
$
 W_3=E_3-T_3-9(n-2)(E_2-T_2)-6(G_3-n).
$

Define the corrected quantity $J(n)=(E_2-T_2)+W_3$. It counts all ordered presentations of disjoint nontrivial relations at exactly their primitive lengths, two or three. Cancelling to a one-term relation is impossible on distinct sites. Each support contributes at least two orientations and at most $6^6$ signed assignments times $36$ choices of orders. For **every row and prefix** this gives
$
 2e(n)\le J(n)\le36\cdot6^6 e(n).
$
This is a pointwise equivalence even for rows with arbitrarily many pair-sum collisions. The uncorrected excess has a further consequence. If $E_3(n)-T_3(n)=O(n)$ across the prefixes of one infinite row, then $P_3(n)+P_4(n)=O(1)$ by the padded-presentation formula. These are increasing integer counts, so the entire row has only finitely many pair-sum collisions. Removing their finitely many sites leaves a Sidon row. Conversely, finitely many pair collisions and $W_3(n)=O(n)$ imply $E_3(n)-T_3(n)=O(n)$.

The finite checker `node verify_linear_collision_density.js` compares proper disjoint supports with cancellation of all triple collisions, tests the ordinary B₃ condition on every subset of three example rows, and checks every prefix of every maximum-deletion selection. For each example the ordered sixth moment, trivial-multiset formula, support lower bound, and corrected fourth/sixth-moment identity are checked on every prefix. A further exhaustive test checks the padded-presentation coefficients on every subset of a small integer interval. A separate hypergraph with two high vertices has 20 projected indicators but only ten distinct projections. Exhausting all 4,096 selections verifies the covariance count with those multiplicities retained. These checks exercise the finite encodings used in the proof.

The remaining unrestricted question is whether a bounded-cubic row with $e(n)=O(n)$ exists. The extraction and the equivalence here are mathematical proofs. Pinned Lean 4.33.1 checks the deterministic deletion step for arbitrary ordered families in `LinearCollisionPruning.lean`. The three theorems prove independence, the loss bound at every prefix, and invariance under changes to future selections. The [kernel receipt](receipts/linear-collision-pruning-lean-4331.json) records all three. The high-degree split, variance estimate and probability/compactness step still require formalization.
