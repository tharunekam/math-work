# Rigidity of universally square-free edgewise aggregation

Given $k$ square-free input graphs on the same cube, collect the input bits of an edge into a set $A\subseteq[k]$ of copies retaining that edge. In direction $i$ the output retains the edge exactly when $A\in\mathcal F_i$. The Boolean rule can depend on the direction. Assume that these rules always produce a square-free graph for arbitrary square-free input graphs. Give the directions weights $\pi_i$ summing to one, with $\max_i\pi_i\le1/4$. Let $\mu_p$ denote the product law of a random subset of copies, each present independently with probability $p$.

**Theorem.** For $1/2\le p\le2/3$, put $p'=\sum_i\pi_i\mu_p(\mathcal F_i)$. Then $p'\le p$. If $\delta=p-p'$ there are an input index $t$ and a set of directions of weight at least $1-C\delta$ on which every retained output edge is retained in copy $t$, for an absolute constant $C$. In addition
$$
 \sum_i\pi_i\,\Pr_{\mu_p}\{1_{\mathcal F_i}(A)\ne1_{\{t\in A\}}\}\le C\delta.
 \tag{1}
$$
The conclusion about rare exceptional directions is substantive for small loss. In particular, exact density preservation forces the output rule on every positive-weight direction to be the same input coordinate, for all input bit strings.

For independent uniform cube isometries of a single graph of edge density $p$, the $k$ bits on each fixed edge really do have law $\mu_p$. The theorem therefore bounds the expected density loss needed to alter the vacancy by this operation. For every realization and every choice of input graphs, an empty square of copy $t$ remains empty whenever both its directions are outside the exceptional set. Consequently the output can decrease its ordered-direction weighted vacancy relative to that copy by at most $2C\delta$, with zero vacancy weight on repeated axes. Ordinary geometric squares introduce the factor $n/(n-1)$ for uniform directions. In expectation, an additional edit of relative edge mass $\eta$ alters vacancy by at most $4\eta$ under the same weighted convention. This treats expectation over the random copies, universal square-free preservation by the rule before any final repair, and a rule applied independently at each edge. It leaves open graph-specific and nonlocal replacements.

## The four-set condition and the exact density inequality

The universal preservation assumption is equivalent to
$$
 A,A'\in\mathcal F_i,\quad B,B'\in\mathcal F_j,\quad i\ne j
 \quad\Longrightarrow\quad A\cap A'\cap B\cap B'\ne\varnothing.
 \tag{2}
$$
Indeed an output square requires all four acceptances. Some input contains this whole square precisely when the intersection contains an input index. Conversely any four sets with empty intersection can be realized on the four edges of one square by square-free input graphs containing only the prescribed edges there. Even if universality is requested only for isometries of a single supplied graph, (2) follows when the requirement ranges over all supplied graphs in dimensions $n\ge6$: place representatives of the 15 nonfull patterns in separate parallel square faces, use only the prescribed edges in those faces, and map any desired face to the tested face independently in each copy.

Write $\mathcal U_i$ for the upwards closure of $\mathcal F_i$. The closures still satisfy (2). At $q=3/4$, independently in each input copy omit a uniformly chosen one of the four sides of a test square and retain the other three. The marginals of the four sets are $\mu_q$. By (2) at most three closures can accept. Thus
$$
 \mu_q(\mathcal U_i)+\mu_q(\mathcal U_j)\le 2q
 \quad(i\ne j).                                                    \tag{3}
$$

For an increasing nonconstant Boolean function let $u(s)=\mu_s(\mathcal U)$. In the orthonormal biased Fourier basis, the sum of coordinate conditional variances is $s(1-s)u'(s)$ by differentiating the product law and using the zero-one monotone differences. That sum is also $\sum_S |S|\widehat f_s(S)^2$. In particular
$$
 s(1-s)u'(s)-u(s)(1-u(s))
 =\sum_{|S|\ge2}(|S|-1)\widehat f_s(S)^2\ge0.                     \tag{4}
$$
So $\operatorname{logit}u(s)-\operatorname{logit}s$ is increasing. Integrating from $p$ to $q$ gives $u(p)\le h(u(q))$, where $h(z)=rz/[1-(1-r)z]$ and $r=p/[3(1-p)]$. The bound holds for constants by inspection.

If every closure has $q$-measure at most $q$, this proves the density claim. Otherwise there is exactly one exception, of measure $q+x$ where $0<x\le1/4$, and every other closure has measure at most $q-x$ by (3). Put $D(z)=1-(1-r)z$. Then
$$
 \frac{h(q+x)-p}{p-h(q-x)}=\frac{D(q-x)}{D(q+x)}\le2,
 \qquad p-h(q-x)=\frac{rx}{D(q-x)D(q)}\ge x/3 .
$$
These bounds hold since $1/3\le r\le2/3$. If the exceptional axis has weight $\alpha\le1/4$, the weighted density loss is at least $(1-3\alpha)(p-h(q-x))\ge x/12$. In both cases, take $x=0$ when there is no exception. We have $p'\le p$, $x\le12\delta$, and also
$$
 \sum_i\pi_i (p-\mu_p(\mathcal F_i))_+=O(\delta).
 \tag{5}
$$
For the last assertion, the weighted total positive excess above $p$ comes only from the possible exceptional axis and is $O(x)$; subtract the signed total to get (5).

## From small loss to one common input

We give the quantitative compactness argument so that the constants do not depend on the number of input graphs. For one increasing function with $u(p)\ge p-e$ and $u(q)\le q+x$, consider the interval $I=[17/24,35/48]$ strictly between $p$ and $q$. If $e+x$ tends to zero, (4) bounds $|\operatorname{logit}u(s)-\operatorname{logit}s|$ uniformly there by $O(e+x)$. Integrating (4), or the derivative of the logit difference, shows that at some $s\in I$ the right side of (4) is at most $O(e+x)$. In particular $\eta=\sum_{|S|\ge2}\widehat f_s(S)^2=O(e+x)$.

Here is an elementary Boolean degree-one stability estimate at this $s$. Let $L=u(s)+\sum_j a_j X_j$ be the projection onto constants and the individually standardized bits, which are independent under $\mu_s$. We have $\|L-f\|_2\le\sqrt\eta$, and $\sum a_j^2\le1/4$. The eighth moment of $L$ is uniformly bounded: Hoeffding's bound applied to each centered bounded variable $a_jX_j$ gives a Gaussian moment-generating bound with an absolute variance proxy, since $s\in I$. Interpolating the second and eighth norms gives $\|L-f\|_{8/3}=O(\eta^{1/3})$. Since $f^2=f$, Hölder gives $\|L^2-L\|_2=O(\eta^{1/3})$. Its distinct two-bit coefficients are $2a_i a_j$, hence $\sum_{i<j}a_i^2a_j^2=O(\eta^{2/3})$. The sum $\sum a_i^2=u(s)(1-u(s))-\eta$ is bounded away from zero. Its largest term therefore accounts for all but $O(\eta^{2/3})$ of the sum, by comparing $\sum a_i^4$ with $(\max_i a_i^2)\sum a_i^2$. Rounding the conditional expectation on that one bit to its nearest Boolean value costs probability at most twice the conditional variance. The rounded rule is increasing and, for small $e+x$, nonconstant since $u(s)$ stays away from zero and one. Thus $f$ disagrees with a coordinate $t$ on $O((e+x)^{2/3})$ of $\mu_s$.

The same agreement tends to one at $p$, uniformly in $k$. On $\{t\notin A\}$, the conditional false-positive probability decreases when $s$ is lowered to $p$, by monotonicity. Its unconditional value at $p$ is at most $(1-p)/(1-s)$ times its value at $s$. The total disagreement at $p$ is twice the false-positive probability plus $p-u(p)$, hence is $O((e+x)^{2/3}+e)$.

Take a small fixed $\tau>0$ and call a direction good if $(p-\mu_p(\mathcal F_i))_+\le\tau$. Bad directions have weight $O(\delta)$ by (5). For sufficiently small $\tau,\delta$, every good upwards closure has disagreement less than $1/100$ with one input coordinate under $\mu_p$. Two good directions cannot have different such indices. To see this independently in each copy, use an all-zero square column with probability $1-4p/3$, and otherwise a uniformly random three-edge column. Each side has marginal $p$. If the first direction reads index $a$ and the second reads a different index $b$, the probability that both parallel sides in each of those respective columns are present is $(2p/3)^2\ge1/9$. The four approximations together cost at most $4/100$. This would give four acceptances even though no column is full, contradicting (2).

Let $t$ be this common coordinate. In fact every good closure is a subset of the star $\{A:t\in A\}$. Otherwise choose $A\in\mathcal U_i$ missing $t$, and choose another good direction $j$. Such a partner exists since good directions have total mass $1-O(\delta)$ and no individual weight exceeds $1/4$. On all the other input coordinates draw three sets simultaneously with $p$-biased marginals and empty triple intersection: independently in each coordinate, with probability $3p/2$ put it in a uniformly chosen pair of the three sets and otherwise in none. Add $t$ to all three sets. One is tested in $\mathcal U_i$ and two in $\mathcal U_j$. Each is accepted with probability at least $1-(1/100)/p$ by the established agreement. With positive probability all three are accepted. Their intersection with $A$ is empty, contradicting (2). Thus the original good rules also only delete from copy $t$. Their disagreement mass is exactly $p-\mu_p(\mathcal F_i)$; the remaining directions cost at most their total weight. This proves (1), enlarging $C$ to cover density losses bounded away from zero.

The unrestricted three-cube degree estimate in **three_cube_degree_defect.md** places cofinal densities of square-free cubes strictly below $2/3$. Indeed put $L=2f_1+f_{2a}+4f_{2p}=8p-12\lim\mathbb E(D/n)^2$. Its limiting inequality implies $7L\ge p+L^2/(16p)$ when $p>0$. Thus $L/(4p)\ge14-\sqrt{195}$. Jensen gives $L/(4p)\le2-3p$, or $p\le(\sqrt{195}-12)/3$. Near-maximizers at densities approaching $1/2$ from below can also be handled on a fixed neighborhood to the left of $1/2$: for example on $[0.49,1/2]$ the ratio in the proof above is strictly less than three, so the positive coefficient arising from $\alpha\le1/4$ remains uniform. The elementary bound is used here only to locate the density range of this method.

The companion replay enumerates all ordered pairs of Boolean rules through three input copies. It constructs the legal four-edge columns independently of (2), verifies upward closure and the three-set star bound, and tests the three rational biases $1/2,3/5,2/3$ on every compatible four-direction multiset. Exactly the common-copy rules attain equality in this census. It also checks the excess-log-odds inequality for every increasing rule through four inputs.

## Graph-specific repairs on independently relabelled copies

Let $a>0$ be a lower bound on the probability of each pattern in a specified set $R$ of labelled square patterns of the input graph under a uniform cube isometry. Write $\eta$ for the expected weighted edge fraction edited after the edgewise rule is applied, and assume the edited graph is square-free in every realization. Write $\delta_+=(p-p')_+$ for the density loss before the final edit, clipped at zero. The post-edit density differs from $p'$ by at most $\eta$ in expectation. Repeated directions have zero square weight. For independently sampled directions of law $\pi$, declare a repeated draw bad, and declare a distinct pair bad if it admits four accepted sides using only columns from $R$. Then
$$
 \beta:=\Pr\{\text{bad pair}\}\le \|\pi\|_\infty+4\eta/a^k.       \tag{6}
$$
Indeed a forbidden configuration for the two rules prescribes at most one column per input copy. Independent isometries give those simultaneous columns probability at least $a^k$ on a uniformly rooted square. An output full square must touch an edit, and the union bound over its four sides gives $4\eta$. This argument allows the repair to examine the entire output and every input.

First take $R$ to include all 15 nonfull patterns. Sample four direction indices independently with law $\pi$. On the event that none of their six pairs is bad, their four rules are universally compatible. That event fails with probability at most $6\beta$. Their sample-average input minus output density is nonnegative on the compatible event. Its expectation on that event, with the indicator included, is at most $\delta_++6\beta$, since its absolute value is at most one. The equally weighted four-rule theorem above implies that on such a tuple below a sufficiently small fixed loss threshold, **all four** rules are contained in the same coordinate star and each is within $1/100$ of it under $\mu_p$. Define $c_t$ to be the $\pi$ mass of directions with both properties for input copy $t$. The labels are disjoint because two coordinate functions differ with probability $2p(1-p)>2/100$. Markov's inequality and the independent index draws now give
$$
 \sum_t c_t^4\ge 1-O(\delta_++\beta),\qquad
 \max_t c_t\ge 1-O(\delta_++\beta),                               \tag{7}
$$
using $\sum_t c_t^4\le(\max_t c_t)^3\sum_t c_t$. Thus there is a common copy $t$ from which all but $O(\delta_++\beta)$ axis weight can only delete. On those axes the expected Hamming change is exactly $p-\mu_p(\mathcal F_i)$. The other axes have total mass $O(\delta_++\beta)$, so total Hamming change from copy $t$ is $O(\delta_++\beta)$. After repairs the expected change is $O(\delta_++\beta+\eta)$, costing at most four times this quantity in weighted vacancy. This conclusion is useful even for a sequence of growing copy counts if $\eta/a^k\to0$.

**Increasing rules on arbitrary high-density inputs.** For increasing rules it suffices that $R$ contain the four three-edge patterns. Every forbidden configuration meeting (2) with empty intersection extends, in each column separately, to a three-edge pattern. Writing $f_3$ for the input fraction of three-edge squares gives $4p\le 2+f_3$ by counting edges in a square, and all four labelled patterns have probability $f_3/4\ge p-1/2$. Thus (6)–(7) with $a=p-1/2$ apply to every square-free input of density $p>1/2$. In particular the same conclusion holds for arbitrary increasing rules on boundedly many copies, a fixed positive density gap above one half, diffuse direction weights, and an $o(1)$ expected editing budget.

**Arbitrary rules with flexible square patterns.** Say that $R$ has the following two properties. It contains the four three-edge patterns, and for every choice of three side bits, at least one choice of the fourth gives a member of $R$. These properties hold for all patterns with zero, one, or three edges. They also hold for all patterns with zero, two, or three edges. In either case an input with all the indicated pattern masses at least $a$ suffices, even if other patterns have zero mass.

Compress all direction rules upwards in one input coordinate: on each two-point fiber of that coordinate replace the values at $0,1$ by their minimum and maximum. This preserves compatibility on $R$ for every direction pair that was compatible before. In a hypothetical new violation, the column at that coordinate is not full and has a zero side. The acceptances at the other three sides each lift to at least one accepted original value. At the zero side both original values are accepted, so we can choose its value to complete the other three to a column in $R$. All other columns stay fixed. This would already have violated compatibility. Successive coordinate compressions preserve earlier monotonicity, and the resulting increasing rules on a compatible tuple satisfy (2). For $p>1/2$ a compression increases the product measure by $2p-1$ times the Hamming distance between the old and compressed rule. On a compatible four-tuple the weighted gain from all shifts is at most the original loss since the compressed density is at most $p$. Its mean over compatible tuples is at most $\delta_++6\beta$. Consequently the global expected weighted Hamming distance to the compressed system is at most $(\delta_++6\beta)/(2p-1)+6\beta$, by splitting off the incompatible tuples. Apply (7) to the compressed rules and then use this Hamming bound for the original ones. For $p\ge1/2+\varepsilon$, the output after editing lies within $O_\varepsilon(\delta_++\beta+\eta)$ expected Hamming distance of one fixed input. Original nonmonotone rules need not be literally contained in its star.

**An arbitrary-rule result on every superhalf input through four copies.** In a square-free graph with $n$ directions and ordinary density $p$, the void square fraction $v$ satisfies
$$
 v\ge \frac{n(2p-1)^2-1}{n-1}.
$$
Indeed the expected product of two incident signed edge flags on a square, averaged over its four corners, is the indicator of an empty face minus the indicator of a face with two parallel edges. Expand and apply Jensen to the square of the sum of all incident signed flags. Together with the $f_3$ estimate, the five patterns $R_0$ consisting of the empty pattern and the four three-edge patterns each have probability bounded below by a constant depending only on $\varepsilon$ if $p\ge1/2+\varepsilon$ and $n$ is sufficiently large.

For $k\le4$ the following finite statement uses only $R_0$. If a Boolean rule $F$ is compatible with itself using columns from $R_0$, its $\mu_p$ mass is at most $p$ for $1/2\le p\le2/3$. For $p>1/2$, equality is possible only for the $k$ projections. The accompanying exhaustive certificate builds the $5^k$ physical square tuples, tests every Boolean truth table, and certifies the entire interval using integer coefficients. Explicitly, if $h_j$ counts its accepted words of Hamming weight $j$, substitute $p=(1+2t)/(2+3t)$. The coefficients of
$$
 (1+2t)(2+3t)^{k-1}-
 \sum_{j=0}^k h_j(1+2t)^j(1+t)^{k-j}
$$
are nonnegative for every self-compatible rule. Every nonprojection has a positive coefficient and a strictly positive leading-degree-$k$ coefficient (handling $p=2/3$). For $k=4$ there are 4,317 self-compatible truth tables, of which four are projections.

For the graph consequence write $M=2^{2^k}$. Each self-incompatible table of direction mass $c_F$ contributes $c_F^2$ to the bad-pair probability including the diagonal. Hence their combined mass is at most $\sqrt{M\beta}$. The finite certificate and compactness on $[1/2+\varepsilon,2/3]$ give a fixed positive measure gap for the remaining nonprojection rules. Consequently nonprojection mass is $O_{k,\varepsilon}(\delta_++\sqrt{M\beta})$. Two distinct projections form an incompatible pair using just three-edge columns, so all but $O_{k,\varepsilon}(\delta_++\sqrt{M\beta}+\beta)$ weight projects to one common copy whenever these errors tend to zero. This applies to every square-free input with density in the stated interval without a separate assumption on one-edge or two-edge squares. It is a finite conclusion through four copies.

**Small input perturbations with full pattern support.** One may ensure all 15 pattern masses before choosing a replacement. In a cube of dimension $m$, take any signing with odd edge parity on every square (for instance in direction $i$ use the parity of the bits in axes $j<i$). Add independent uniform vertex bits to incident edge signs, and independently keep each positive edge with probability $1/2$. On each square the switched sign pattern is uniform among the eight odd patterns: vertex switching has precisely the two constant assignments in its kernel on a four-cycle. Every prescribed nonfull pattern is contained in an odd pattern with at most three edges, so its final probability is at least $1/64$. Disjoint squares have independent local randomness, and two random squares intersect with probability at most $16/2^m$. Chebyshev's inequality, followed by a union bound over the 15 patterns, yields a deterministic square-free graph having every labelled pattern with frequency at least $1/128$ for all sufficiently large $m$ (use uniformly rooted ordered squares for labelling).

For any given square-free $Q_n$ input, delete all edges in $t$ fixed directions and replace the restriction on one of the $2^t$ parallel $(n-t)$-faces by this graph. The global change is at most $t/n+2^{-t}$, and each pattern has probability at least $2^{-t}(n-t)(n-t-1)/(128n(n-1))$ on a uniform oriented square. Thus for any bounded $k$ and prescribed $\eta_n\to0$, choosing $t\to\infty$ sufficiently slowly gives arbitrarily close input sequences on which every such density-preserving, possibly nonmonotone $k$-copy rule followed by expected repair $\le\eta_n$ preserves the vacancy up to $o(1)$. The same conclusion holds for growing $k$ whenever these displayed rates permit it. These obstructions use independent uniform isometries for the input copies.
