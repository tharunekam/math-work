# A quantitative finite-volume formulation of Wästlund's ghost recurrence

The registered integral is now [identified in Lean with the independent exponential board](exponential-board-lean-scope.md). For the subsequent identification with Theorem 8, the following ordinary derivation makes the small-rate limit uniform and separates the deterministic locality requirement from the probability calculation. Throughout first take real $t\le0$. Costs are nonnegative. The estimates also hold for complex $\Re t\le0$.

## Testing optimality after revealing row costs

The literal alternatives of [Wästlund v1, Lemma 4](https://arxiv.org/html/2602.07563v1#S3.SS2) have a counterexample. Take one ordinary row, one column, and a size-one matching using its ordinary edge of cost 2. Let the ghost edge have cost 1. The unique cheaper matching introduces a ghost edge and drops the ordinary row. Thus it neither introduces a new ordinary row with the ghost set fixed nor preserves the old ordinary-row set when introducing the ghost.

The needed locality property follows from the paper's preceding Lemma 2. Split the ghost into one augmented row for each of its edges, with a single allowable column per such row. Apply ordinary matching locality, which permits an improving exchange introducing **at most one new augmented row**. An improvement may remove an ordinary row on insertion of a ghost, remove a ghost row on insertion of an ordinary row, or use the same augmented rows. For the application to a particular matching of cost $v$, missing edges of the augmented graph can be assigned the common finite cost $v+1$; no improvement can contain them.

Freeze the augmented rows of the proposed matching. Reveal all their available ordinary costs and selected ghost costs. For each column also reveal the minimum cost among edges from augmented rows outside this frozen set. These values suffice to test optimality. Indeed if a cheaper matching exists, ordinary locality gives one with at most one new augmented row. When such an edge occurs, replacing it by the cheapest outside edge of its column cannot increase the cost or introduce a row conflict. Conversely any matching evaluated with these cheaper values and at most one new row can be realized by the corresponding true cheapest outside edge. The identity of the outside minimizing row is unnecessary to perform the cost test. In the subsection-3.3 application to a size-$(k-1)$ matching, at least one ordinary row lies outside the frozen set because $m\ge k$. This permits use of a genuine finite edge in every column.

## A uniform estimate for the ghost-rate limit

Condition on the ordinary board. Set $B$ to the sum of all ordinary entries. The minimum cost of both the full $k$-matching and the $(k-1)$-matching with one distinguished column deleted is at most $B$, by taking a feasible all-ordinary matching. Any ghost with cost greater than $B$ can therefore be disabled in both calculations. Ordinary and finite-enabled ghost ties have measure zero by absolute continuity and distinct linear cost forms. The bound $B$ has moments of every integral order.

Take the $n$ independent ghost costs of rate $h>0$. Let $Y$ be a statistic of modulus at most one depending on the relevant optima, zero unless at least $d$ ghost edges have cost at most $B$. Suppose disabling edges above $B$ leaves it unchanged. For each $d$-element subset $S$ of columns, let $Y_S(x)$ be the same statistic with just those edges enabled at costs $x\in[0,B]^S$. Then
$$
 \left|h^{-d}\mathbb E[Y\mid\text{ordinary board}]
       -\sum_{|S|=d}\int_{[0,B]^S}Y_S(x)\,dx\right|
 \le h B^{d+1}\left[n\binom nd+\binom n{d+1}\right].
$$
For exactly the cheap set $S$ of size $d$, the density after scaling is $\exp[-h(\sum_{b\in S}x_b+(n-d) B)]$. Its deviation from 1 is at most $hnB$. For at least $d+1$ cheap edges, a union bound over $(d+1)$-subsets gives probability at most $\binom n{d+1}(hB)^{d+1}$. Inputs with fewer than $d$ cheap edges contribute zero. This proves the display, also for $d=0$ and $d=n$. Averaging over the ordinary board preserves its $O(h)$ rate.

In particular define $F_d$ for matching size $k$ to be the sum of the resulting Lebesgue integrals of $e^{t C}$ over $d$ enabled ghosts, with indicator that all $d$ are used by the optimum. Define $G_d$ similarly for matching size $k-1$ with the distinguished column $b$ deleted. Define $A_d$ via the cost $C$ of the full matching with $b$'s ghost disabled but the use of all $d$ enabled ghosts tested in the smaller matching. The mixed small-rate expectation $h^{-d}\mathbb E[e^{tC}\mathbf1_{\{\text{smaller optimum uses }d\text{ ghosts}\}}]$ tends to $A_d$: if $b$ belongs to a cheap set of size $d$, that smaller event is impossible. These definitions make sense also by integrating over the entire orthant, since any selected ghost has cost at most $B$.

## Integrating out the distinguished edge exactly

Fix an enabled $S$ away from $b$, $|S|=d$. Write $P$ for the smaller optimum cost and $V$ for the full optimum cost with the distinguished ghost disabled. Nonnegativity implies $P\le V$, because one can remove one edge from a full optimum and obtain a feasible smaller matching avoiding $b$. Enabling the distinguished ghost at cost $x$ gives full optimum $\min(V,P+x)$: if it is used, the other edges are an optimal smaller matching, and the distinguished ghost creates no ordinary-row conflict. Thus, when the smaller optimum uses all of $S$, ordinary one-variable integration gives
$$
 e^{tV}-e^{tP}=\int_0^{V-P} t e^{t(P+x)}\,dx.
$$
Apart from the single switching point, the integration range is exactly where the full optimum uses the distinguished ghost and every edge of $S$. Summing over $S$ on the left gives $A_d-G_d$. Symmetry of the ordinary board and its enabled-column integral gives a fraction $(d+1)/n$ of $F_{d+1}$ on the right: each enabled set of size $d+1$ contains $d+1$ distinguished-column choices, and all $n$ distinguished choices give the same expectation. Therefore
$$
                   A_d=G_d+(d+1)t F_{d+1}/n .
$$
This step uses finite ghost volumes and an exact pointwise identity. No interchange between a derivative and a small-rate asymptotic is needed.

## The remaining independence step

At positive ghost rate, the [ghost nesting and independent race argument](https://arxiv.org/html/2602.07563v1#S3.SS3) gives the two coefficients relating the ghost counts of the larger and smaller optima. Conditional on the smaller optimum having $d-1$ ghost edges, the new edge is a ghost with probability $h/(m-k+d+h)$ independently of the larger cost. Conditional on its having $d$ ghosts, the new edge is ordinary with probability $(m-k+d+1)/(m-k+d+1+h)$ independently of that cost. The corrected locality certificate above is used to justify the information revealed in this argument. In particular, the cost of the larger optimum is determined by the revealed rows and each eligible column's minimum outside those rows. Given these minima, each eligible column's hidden minimizing label has the same independent exponential-race probabilities. Columns occupied by previously chosen ghost edges cannot supply the new edge by nesting.

Apply the uniform estimate to those mixed expectations after splitting according to the smaller ghost count. For $d\ge1$ this gives
$$
                 F_d=A_{d-1}/(m-k+d)+A_d.
$$
For $d=0$ the value is $F_0=A_0$. Eliminating the $A$ variables produces the stated ghost recurrence, with the $d=0$ equation treated separately even when $m=k$. Existing analytic continuation for the cost transform recovers the complex rational identity from real negative $t$.

The named ordinary nesting and exponential-race independence inputs have not been implemented in Lean here. The empirical spectral condition and complete Conjecture 11 also remain unproved. The explicit local counterexample concerns the wording of v1's locality statement and does not contradict the recurrence derived with the ordinary at-most-one-row replacement.
