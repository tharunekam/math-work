# Independent thinning of bounded groups cannot give a logarithmic limit

Partition the nonnegative integers into deterministic groups of size at most a fixed integer $K$. For each nonempty group, choose a random subset, independently across groups. Suppose the probability of choosing the empty subset is at least a fixed $\eta>0$ for every group. For the union $A$ of the chosen subsets, let $r(n)$ count ordered representations as the sum of two members of $A$. Then

$$
\mathbb P\!\left(\lim_{n\to\infty}\frac{r(n)}{\log n}
                  \text{ exists in }(0,\infty)\right)=0.
$$

The locations of group members may be arbitrarily far apart. The distribution on subsets within a nonempty group may have arbitrary dependence. The result excludes independent bounded groups as a rounding scheme. It leaves open constructions that guarantee a selection from each group, couple distinct groups, or use groups of unbounded size.

## Reduction to deterministic bundles

Let $p_i$ be the nonempty probability for group $i$. Generate a Bernoulli flag $Z_i$ of parameter $p_i$ and, independently of every flag, sample a shape $B_i$ from the conditional law of the subset given it is nonempty. Return $B_i$ when the flag is one and the empty set otherwise. For $p_i=0$ choose the empty shape. Taking these pairs independently reproduces the original law. Condition on the entire sequence of shapes; the flags are still independent and $p_i\le1-\eta$. It suffices by integration to prove the theorem for every deterministic choice of shapes. All remaining probabilities and expectations refer to flags at fixed shapes.

In a given row $n$, draw one edge between distinct shapes $B_i,B_j$ for all representations they produce together, with integer weight equal to the total number of ordered representations across them. Within-shape representations produce a loop with their ordered count as its weight. Ignore zero weights. A non-loop contributes $w_e Z_i Z_j$, and a loop contributes $w_e Z_i$. Every weight is between 1 and $2K$. A vertex is incident to at most $K$ distinct edges, counting a loop once, since each member has only one possible partner in row $n$. Greedy coloring therefore splits all terms into at most $2K+1$ matchings, and terms within each matching are independent.

Write $\mu_n=\mathbb E r(n)$. Each term has variance at most $2K$ times its expectation. Cauchy–Schwarz applied to the sum of centered matching sums gives $\mathrm{Var}(r(n))\le 2K(2K+1)\mu_n$.

## Calibration and deficit probability

If $\mu_n/\log n$ has a finite subsequential limit $d$, choose a further subsequence with summable $1/\log n$. The row variance bound and Chebyshev imply $r(n)/\log n\to d$ there almost surely. If the deterministic ratio has $+\infty$ as a subsequential limit, choose a further subsequence with summable $1/\mu_n$; there $r(n)/\mu_n\to1$ almost surely. Applying this argument to two distinct cluster values excludes convergence when the deterministic ratio oscillates. Its convergence to zero or infinity also excludes a finite positive limit. Thus the remaining case is $\mu_n\sim c\log n$ with $0<c<\infty$, and on an event of probability one any limit of the entire sequence must equal $c$.

Choose $\delta>0$ small relative to $c,K,\eta$. Some matching carries at least $\mu_n/(2K+1)$ expected mass. For all sufficiently large $n$, select terms from it with total expectation between $\delta\log n$ and $\delta\log n+2K$, stopping when the lower threshold is first reached. Let $D$ be the event that every selected term vanishes. Each selected term is nonzero with probability $q_e\le1-\eta$, and its expectation is $w_eq_e\ge q_e$. Independence within the matching and $-\log(1-q)\le q/\eta$ on this range give

$$
\mathbb P(D)\ge \exp[-(\delta\log n+2K)/\eta].
$$

For independent Bernoulli flags two increasing functions have nonnegative covariance. This follows by induction on the number of flags using conditional covariance; for one flag it follows by multiplying the two nonnegative increments. Thus a decreasing event such as $D$ does not raise the conditional expectation of any increasing function. The remaining row terms are increasing and nonnegative and have unconditional mean at most $\mu_n-\delta\log n$. Conditional on $D$, Markov's inequality gives probability at least $(\delta\log n/2)/(\mu_n-\delta\log n/2)$ that their sum is at most $\mu_n-\delta\log n/2$. This is bounded below by a positive constant for large $n$. Consequently the deficit event $L_n=\{r(n)\le\mu_n-\delta\log n/2\}$ has probability $\gg n^{-\delta/\eta}$.

## Simultaneous deficits on dyadic shells

Let $N\le n<2N$. Over just the shapes meeting $[0,2N]$, put $P=\sum_i p_i$. Each such retained shape contributes at least one member there. Positivity and Jensen yield

$$
P^2\le (\mathbb E|A\cap[0,2N]|)^2
\le \mathbb E|A\cap[0,2N]|^2
\le\sum_{n\le4N}\mu_n=O(N\log N).
$$

In the total row count $\sum_{N\le n<2N}r(n)$, each single-shape coefficient is at most $K^2$ and each two-shape coefficient is at most $2K^2$. Disjoint sets of flags give zero covariance. For distinct two-shape terms sharing one flag, the product expectation is the product of the three participating probabilities times the coefficient product. Identical two-shape terms and loop–edge pairs cost products of two probabilities, and loop variances cost one. Summing gives $\mathrm{Var}(\sum r(n))=O_K(P^3+P^2+P)$.

For any two rows, the covariance of their deficit indicators equals that of their complementary upper threshold indicators. Expand each integer count as $r(n)=\sum_{t\ge1}1_{r(n)\ge t}$. Every pair of upper threshold indicators has nonnegative covariance by the increasing-function inequality. The selected complementary threshold covariance is thus bounded above by $\mathrm{Cov}(r(n),r(m))$, also for $n=m$. The large-$n$ thresholds lie between 1 and the largest possible row count.

The number $T$ of deficit rows has $\mathbb ET\gg N^{1-\delta/\eta}$ and variance at most $O_K((N\log N)^{3/2})$. Take $\delta/\eta<1/4$. Chebyshev bounds $\mathbb P(T=0)$ by $O(N^{-1/2+2\delta/\eta}(\log N)^{3/2})$, summable over dyadic $N$. Almost surely every sufficiently large dyadic shell contains a deficit. These rows contradict convergence to $c$, completing the proof.

This argument concerns the probabilistic construction strategy. The existence question for unrestricted sets remains open.
