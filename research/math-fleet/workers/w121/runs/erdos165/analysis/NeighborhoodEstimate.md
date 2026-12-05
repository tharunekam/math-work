# An independent-set bound from sampling one neighborhood

For a triangle-free graph G, the size of a sampled independent set and the expected order and size of the subgraph left available can all be computed from vertex degrees, vertex codegrees, and edges outside one neighborhood. This gives a lower bound on the independence number α(G). The open step is a quantitative inequality for these local statistics on triangle-saturated graphs near the Ramsey threshold.

## Exact finite moments

Fix a vertex v, its neighborhood D of size d, and an integer 0 ≤ q ≤ d. Draw S uniformly from the q-subsets of D. All vertices of S are independent. Exclude v, all of S, and every vertex adjacent to S. Write X for the set of remaining vertices. Define O = V(G) ∖ (D ∪ {v}). For x in O let cₓ = |N(x) ∩ D| and set

$$
h_q(c)=\frac{\binom{d-c}{q}}{\binom{d}{q}}
\qquad(0\le c\le d).
$$

The numerator counts samples avoiding c marked vertices, including the zero case when there are too few unmarked vertices. Denote the induced edge set on O by E(O). The following expectations are over S.

$$
\begin{aligned}
A=\mathbb E|X| &= d-q + \sum_{x\in O} h_q(c_x),\\
B=\mathbb E|E(G[X])| &= \sum_{x\in O}c_x h_q(c_x)
   +\sum_{\{x,y\}\in E(O)} h_q(c_x+c_y).
\end{aligned}
$$

Exactly d−q vertices of D survive. A vertex x in O survives precisely when S misses N(x)∩D. If x survives, all cₓ neighbors it has in D also survive. This counts the edges from D to O once. For adjacent x,y in O, their neighbor sets in D are disjoint, since a common neighbor would form a triangle. Their edge survives precisely when the sample misses the union of those two sets. There are no edges internal to D. These observations give both equalities by summing indicators.

## Finite lower bound and its proof

Let F be Shearer’s finite-graph independence function. It has F(0)=1, F(1)=1/2 and, for t>0 with t≠1,

$$
 F(t)=\int_0^1\frac{1-u}{1-u+tu}\,du
     =\frac{t\log t-t+1}{(t-1)^2}.
$$

A triangle-free graph on m>0 vertices with average degree t has an independent set of size at least mF(t). F is convex. Both the finite-graph bound and the supporting-line estimate at positive t occur in the credited canonical formalization. [Shearer’s paper](https://doi.org/10.1016/0012-365X(83)90273-X) · [Supporting-line lemma at line 114 and graph induction at line 363](https://github.com/lefttosolve2/open-math-agents/blob/bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5/proofs/Erdos165.erdos_165.variants.upper.lean#L114)

Define H(v,q)=q when A=0, and otherwise define

$$
 H(v,q)=q+A F(2B/A).
$$

**Finite estimate.** Every v and q satisfy α(G) ≥ H(v,q).

The union of S and an independent subset of X is independent. Write m=|X| and e=|E(G[X])|. Apply Shearer to G[X] when m>0. If B>0, a supporting line to F at t=2B/A has a slope b such that

$$
 m F(2e/m) \ge mF(t)+b(2e-tm).
$$

For an empty X, define the expression on the left to be zero. Both terms on the right then vanish. Taking expectations cancels the slope correction because 2B=tA. If B=0, every residual graph is edgeless and its independence number equals m. If A=0, the independent q-set alone supplies the bound. The argument uses a supporting line at the ratio of the expectations and therefore does not identify the expected average degree with that ratio.

## Sufficient missing inequality for the prize

For each fixed δ>0 and all sufficiently large k, set

$$
 n=\left\lfloor (1+\delta)\frac{k^2}{2\log k}\right\rfloor+1.
$$

Consider a maximal triangle-free graph G on n vertices with maximum degree below k and average degree above k/2. Here maximal means that adding any missing edge creates a triangle. The proposed sufficient inequality is

$$
 \max_{v\in V(G),\ 0\le q\le d(v)} H(v,q)>k-1.
$$

This is stronger than the desired implication because it prescribes a particular numerical certificate. Its inputs involve only neighborhoods, codegrees and induced edges. It can be tested on a given graph without computing its independence number. The integer slack on the right is necessary.

If the inequality holds, integrality gives an independent k-set. An arbitrary triangle-free candidate with no independent k-set can be enlarged on the same vertices to a maximal triangle-free graph while preserving the absence of an independent k-set. A maximum degree at least k already gives the required independent neighborhood. The sparse case of average degree at most k/2 is covered by the accepted R1.H2 proof, with a smaller positive slack if the displayed threshold is rounded. This yields the sharp upper coefficient after sending δ to zero. HHKP supplies the lower coefficient. This argument leaves the displayed inequality open. The existing R2 dense-case reduction seeks an independent set with large total degree under edge-exchange hypotheses. The proposed test instead requires survival estimates for a uniformly sampled neighborhood. [Canonical sparse case](https://github.com/lefttosolve2/open-math-agents/blob/bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5/proofs/Erdos165.erdos_165.variants.conjecture.R1.H2.lean)

For t=2B/A>1 one simpler sufficient test is

$$
 q+\frac{A^2}{2B}\bigl(\log(2B/A)-1\bigr)>k-1.
$$

It follows from F(t)≥(log t−1)/t. After multiplication by t(t−1)², the difference is (2t−1)log t−t+1≥0, using log t≥(t−1)/t. The simplified test can lose information when the residual graph has small average degree.

## Formal and computational checks

`NeighborhoodSampling.lean` proves the single count `avoiding_subsets`, the summed incidence identity `total_survivors`, and the cancellation step `aggregate_support` in Lean 4.33.1 (819816b2). All three theorems report only propext, Classical.choice and Quot.sound. The SHA-256 of the module is `74d7f6bd2ba499f2cd7a0e9ce42330ba72b5b528522e27cc1a2f5fd515728f6e`. The two graph moment identities and their connection to Shearer are justified above as mathematical statements. Their end-to-end Lean implementation and the asymptotic inequality are outstanding.

`verify_sampling.py` checks both expected counts as rational identities by enumerating all samples, across 204 vertex/sample-size pairs. It computes α independently by subset enumeration. The last column is the largest value of H over all v and q, evaluated in floating-point for illustration.

| Graph | Tests | Actual α | Largest H |
|---|---:|---:|---:|
| Cycle on 5 vertices | 15 | 2 | 2.000000 |
| Cycle on 11 vertices | 33 | 5 | 4.493577 |
| Cycle on 17 vertices | 51 | 8 | 6.802382 |
| Petersen graph | 40 | 4 | 3.356555 |
| Circulant on 13 vertices with distances ±1, ±5 | 65 | 4 | 4.000000 |

The 17-cycle exhibits a finite loss even after rounding the certificate up. It has density far below the difficult regime. The next informative obstruction would be a sequence of maximal triangle-free graphs satisfying the stated high-degree assumptions with every H at most k−1. Such a sequence would rule out this certificate as a universal argument for the prize, even if the graphs possess independent k-sets.

## A homogeneous-codegree diagnostic

Suppose hypothetically that G is d-regular and every nonadjacent pair has the same codegree μ. For O outside a fixed closed neighborhood, write L=|O|. Double counting gives Lμ=d(d−1). Every x in O has d−μ neighbors in O, so, when E(O) is nonempty, the moments reduce to

$$
 A=d-q+Lh_q(μ), \qquad
 2B=L[2μh_q(μ)+(d-μ)h_q(2μ)].
$$

Consider a hypothetical sequence in the hard parameter range with n∼(1+δ)k²/(2 log k), d∼ck, and fixed 1/2<c<1. Then μ∼2c² log k/(1+δ). For q/d→p<1 fixed, the product formula for h implies log h_q(μ)/log k → 2c² log(1−p)/(1+δ), and h_q(2μ)/h_q(μ)²→1. In the range 1+2c² log(1−p)/(1+δ)>0, A∼Lh_q(μ) and 2B/A∼d h_q(μ). Since F(t)∼log t/t, it follows that

$$
 H(v,q)/k \longrightarrow (1+δ)/(2c)+c[p+\log(1-p)].
$$

The correction is nonpositive. At q=d the bound is d when μ>0. This calculation assumes homogeneous codegrees, and does not construct a sequence of graphs with these parameters. It tests a specific obstruction to proving the missing inequality from average codegree alone. A positive argument would need to use codegree dispersion, structural constraints excluding these statistics, or another independent-set bound. The computation above covers fixed p in its stated range; it makes no assertion about all sample sizes in the transition region.
