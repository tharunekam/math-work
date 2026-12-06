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
