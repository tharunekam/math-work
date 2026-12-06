# Permutation-invariant aggregation of independently relabelled copies

Let $H\subseteq Q_n$ be square-free, and take $k$ independent uniform cube-isometric images of $H$. A direction $i$ retains a host edge whenever the number of copies containing it belongs to an arbitrary set $A_i\subseteq\{0,\ldots,k\}$. A subsequent repair can inspect all copies and edit arbitrary output edges to make the graph square-free. Give the directions weights $\pi_i$ summing to one, with $\alpha=\max_i\pi_i$. Let $p'$ be the expected pre-repair weighted density, and let $\eta$ be the expected weighted fraction of host edges edited.

**Theorem.** Suppose the ordinary input density is at least $1/2+\varepsilon$ for a fixed $\varepsilon>0$. As $n,k\to\infty$, if $\alpha,\eta\to0$, then $p'\to0$ and the expected post-repair density also tends to zero. Direction-specific acceptance sets may vary arbitrarily with $H,n,k$. In particular a positive limiting output density cannot survive a vanishing square-repair budget under this symmetry on the input copies. The same conclusion holds if the copies are divided into a bounded number of groups, each of size tending to infinity, and the rules are arbitrary functions of the vector of group counts.

## Six square patterns forced by a density gap

On a uniform rooted square with two ordered distinct directions, label the four sides by two parallel pairs, and let $Z\in\{0,1\}^4$ be its edge vector. It is also the edge vector of a uniform isometric image on any prescribed labelled square. All marginals have mean $p$, the ordinary density. A square has three edges with probability at least $4p-2$, by taking the mean of its edge count. Each of the four weight-three patterns therefore has probability at least $p-1/2$.

The empty square probability $v$ is at least $(n(2p-1)^2-1)/(n-1)$. Indeed, the product of two incident signed edge flags, averaged over all corners of one square, is $1$ on an empty square, $-1$ on a square consisting of a parallel pair, and zero on the other allowed squares. Expanding the second moment of the sum of the $n$ incident signed flags and bounding it below by its squared mean proves the inequality. Thus the zero vector has probability bounded below in terms of $\varepsilon$ for large $n$.

Every nonempty square-free $Q_5$ graph contains a square with one or two edges. If all square counts are zero or three, an empty face in a three-cube forces all twelve edges of that three-cube absent. Indeed, any retained transverse rung forces both rungs and the top side on each side square meeting it. Propagating around the perimeter would give all four top edges. Without rungs, a top side alone would give a one-edge side square. Empty faces consequently propagate to every square in the five-cube, since parallel translations and exchanges of one moving axis within a three-cube connect its squares. Conversely, if all squares have three edges, then $p=3/4$ and all off-diagonal incident signed products have zero average. Jensen would imply $5^2/4\le5$. Both cases prove the claim. A random five-cube restriction is nonempty with probability at least $p$, and has 80 squares. Hence the total mass of the one- and two-edge patterns is at least $p/80$. At least one of the ten individual patterns in these layers has probability at least $p/800$.

Label the four weight-three vectors $v_i=\mathbf1-e_i$. The zero vector, the four $v_i$, and one vector $w$ of weight one or two therefore each have probability at least a common $a_\varepsilon>0$. Their differences generate the entire integer lattice. Indeed the $4$-by-$4$ matrix of $v_i$ has determinant $-3$ and its column lattice lies in the index-three subgroup of vectors whose coordinate sum is divisible by three. The class of $w$ generates the quotient. This last pattern rules out residue-class acceptance rules that four-dimensional Gaussian smoothing alone could miss.

## Uniform local smoothing of the four counts

Let $S_k$ be the sum of $k$ independent copies of $Z$, $\Sigma$ the covariance matrix of $Z$, and $\phi_\Sigma$ the centered four-dimensional Gaussian density with covariance $\Sigma$. Uniformly over these input laws and all $z\in\mathbb Z^4$,
$$
 \left|k^2\Pr(S_k=z)-\phi_\Sigma\big((z-kp\mathbf1)/\sqrt k\big)\right|
 \le C_\varepsilon/\sqrt k.                                         \tag{1}
$$
Here all covariance eigenvalues lie in $[c_\varepsilon,C]$. For the lower bound use the variance formula with two independent draws and the pairs $0,v_i$, whose probabilities are bounded below and whose differences span $\mathbb R^4$. If $|\mathbb E e^{it\cdot Z}|=1$, all six phases agree, hence $t\in2\pi\mathbb Z^4$ by the lattice calculation. By compactness of the finite union of admissible probability simplices, on the torus outside a fixed small neighborhood of zero the modulus is bounded by $1-c_\varepsilon$. Inside that neighborhood the centered characteristic function satisfies
$$
 \log\mathbb E e^{it\cdot(Z-p\mathbf1)}
 =-\tfrac12 t^\top\Sigma t+O(|t|^3)
$$
uniformly, and both this characteristic function and its Gaussian comparison have modulus at most $e^{-c_\varepsilon |t|^2}$. Fourier inversion after $t=u/\sqrt k$ now gives (1). For detail, on $|u|\le k^{1/12}$ the modulus of the difference of the two scaled integrands is at most $C k^{-1/2}|u|^3 e^{-c_\varepsilon |u|^2}$ by the log expansion. The remainder inside the fixed neighborhood is bounded in integral by a Gaussian tail. Outside it the contribution is $O(k^2(1-c_\varepsilon)^k)$. The phase containing $z$ has unit modulus throughout. This proves the uniform error by integration.

Consequently, for each fixed $B$, every tuple in the box $|z_i-kp|\le B\sqrt{k}$ has probability at least $c_{\varepsilon,B}/k^2$ for all sufficiently large $k$. Each one-dimensional marginal is binomial and has maximum atom at most $C_\varepsilon/\sqrt k$. One can see this by applying Fourier inversion and $|1-p+pe^{it}|^2=1-4p(1-p)\sin^2(t/2)$, since $p$ stays bounded away from zero and one (square-freeness already gives $p\le3/4$).

## Consequences for repairs

Write $b_i=\Pr(\operatorname{Bin}(k,p)\in A_i)$. If $b_i\ge s>0$, choose $B=B_s$ so the central box has one-dimensional probability at least $1-s/2$, uniformly in $p,k$. Thus $A_i$ contains at least $c_\varepsilon s\sqrt k$ central counts. Whenever $i,j$ are distinct directions with $b_i,b_j\ge s$, the four sets of permitted central counts have at least $c_\varepsilon s^4 k^2$ tuples. By (1) the full-square probability on this pair is at least $c_{\varepsilon,s}>0$.

If $p'\ge 2s$, directions of this kind have total mass at least $s$. Independent direction draws put weight at least $s^2-\alpha$ on distinct good pairs. Every pre-repair full square touches at least one edit; its expected weighted frequency, counting repeated axes as zero, is at most $4\eta$. Hence $4\eta\ge c_{\varepsilon,s}(s^2-\alpha)$ for all sufficiently large $k$. Taking any fixed $s>0$ proves the first assertion. The post-repair mean differs from $p'$ by at most $\eta$.

With a fixed number $L$ of groups of sizes $k_1,\ldots,k_L$, the count vectors of the groups are independent on each square. A direction with acceptance probability at least $s$ accepts at least $c_{\varepsilon,s,L}\prod_b\sqrt{k_b}$ tuples of marginal counts in a product of central intervals, using binomial concentration and the product upper bound on marginal atoms. Each choice of four such tuples has joint mass at least $c_{\varepsilon,s,L}\prod_b k_b^{-2}$ by (1) in every group. Their sum gives the same positive full-square lower bound. A bounded, varying number of groups follows by considering each of its finitely many values.

## Extra input graphs and distinguished copies

The smoothing proof also applies to independent images of different square-free inputs. It suffices that a fixed positive fraction of the $k$ input graphs have ordinary density at least $1/2+\varepsilon$. For the others the only required bounds are their bounded square patterns and independence. Center the sum by the sum of the individual edge densities, and use the average of their covariance matrices in (1). The rich fraction supplies the uniform lower covariance bound and the characteristic-function decay both near and away from zero. The individual third-order Taylor remainders are uniformly bounded and add under multiplication of the characteristic functions. The one-dimensional marginal is a sum of independent Bernoulli variables with the same $O(1/\sqrt k)$ maximum atom by Fourier inversion using just the rich fraction. The same positive-pair argument applies. For groups, impose this rich fraction in each growing group.

Another extension keeps $h$ distinguished copies of a common input $H$ alongside a bounded number of groups of growing sizes. Allow the output rule to use the distinguished bits individually and the group counts arbitrarily. For $1\le h\le5$, $p\in[1/2+\varepsilon,2/3]$, diffuse axes and $\eta=o(1)$, an output preserving the input density up to $o(1)$ is within $o(1)$ expected weighted edge distance of one of the distinguished copies. In particular its expected vacancy differs by $o(1)$ from that copy's. This uses the five-pattern finite interval certificate of **copy_aggregation_price.md**.

Indeed fix a small $s>0$. In direction $i$ define an $h$-bit Boolean table $F_i$ to accept a distinguished bit string exactly when its conditional output acceptance over the growing groups has probability at least $s$. The total probability of an original acceptance rejected by this table is at most $s$. Consider a pair that violates the four-set physical test for the five patterns comprising zero and the four three-edge columns. Its distinguished copies realize the offending columns with probability at least $a_\varepsilon^h$. Given those columns, the four permissible count sets in the growing groups each have marginal mass at least $s$. The central count argument applies to four different acceptance sets as well, so it gives conditional full-square probability at least $c_{\varepsilon,s,L}>0$. Thus the weighted mass of such pairs, counting the diagonal as bad, is $o(1)$ for fixed $s$. The thresholded tables have expected density at least $p'-s$. The finite projection gap proved for $h\le5$ shows that, if $p'\ge p-o(1)$, some common distinguished projection agrees identically with the thresholded tables on all but $O_{\varepsilon,h}(s)+o(1)$ of the axes. The expected probability of an original acceptance absent from that projection is therefore at most $O_{\varepsilon,h}(s)+o(1)$. Total expected Hamming change equals twice this false-positive mass plus $p-p'$. Letting $s\downarrow0$ yields the result after taking the best of the $h$ distinguished copies at each dimension. The final repair costs an additional $\eta$.

The companion replay enumerates the permitted empty/three-edge three-cubes and checks square connectivity in $Q_5$, the integer indices for all ten choices of the sixth pattern, and exact four-count convolutions for three synthetic input laws. It reports the central tuples still missing at small sample sizes and checks all central tuples in the displayed 24-copy windows.

## Axes with no influential low-order copy statistic

The conclusion extends beyond permutation-invariant count rules. For each direction let $f_i:\{0,1\}^k\to[0,1]$ be its acceptance function, with Boolean rules for deterministic aggregation. Write $\widehat f_i(S)$ for its coefficients in the orthonormal $p$-biased Fourier basis on the copies. For every fixed $s>0$ there are $r,\tau,c>0$ depending only on $\varepsilon,s$ such that, putting
$$
 \mathcal T=\{i:\ \max_{1\le |S|\le r}|\widehat f_i(S)|>\tau\},
$$
the following estimate holds for deterministic aggregation and all sufficiently large $n$:
$$
 p'\le s+\sum_{i\in\mathcal T}\pi_i\,\mathbb E f_i+
       \sqrt{\alpha+4\eta/c}.                                      \tag{2}
$$
In particular a positive-density output with an asymptotically negligible repair needs significant Fourier coefficients on bounded sets of input copies on axes carrying positive output mass. The bounded sets may be different on different axes.

To prove uniformity of the probability-space estimates, use the orbit of the sixth pattern above under the symmetries of the square. If its weight is one, each side position can be varied alone between zero and the corresponding singleton. If its weight is two, choose a member of the orbit missing the given side; adjoining that side gives a three-edge pattern. Thus, for each side position, some assignment of the other three has two completions of probability at least $a_\varepsilon$. For a single Bernoulli side $B$ and the other three bits $W$, the squared maximal correlation is
$$
 1-\frac{\mathbb E\operatorname{Var}(B\mid W)}{p(1-p)}.
$$
Indeed every zero-mean function of a nondegenerate bit is proportional to its centered value, and conditional expectation is the orthogonal projection onto functions of $W$. The two completions provide a term $a_0a_1/(a_0+a_1)\ge a_\varepsilon/2$ in the conditional variance. Consequently the one-versus-rest maximal correlation is at most a common $\rho_\varepsilon<1$, and each binary marginal atom has mass at least $1/4$.

We use the low-influence different-set hitting estimate, Theorem 15 of Hązła, Holenstein and Mossel, *Lower Bounds on Same-Set Inner Product in Correlated Spaces*, together with the noise-smoothing estimate in Theorem 4.2 of Mossel, *Gaussian Bounds for Noise Correlation of Resilient Functions*. The first gives a positive fourfold intersection lower bound for four low-influence functions of means at least $s/2$; its constants depend on the one-versus-rest correlation bound, marginal minimum atom, number of sides and $s$. The second allows every factor to be replaced by its modest independent noise smoothing $T_{1-\gamma}f$ with a prescribed additive fourfold expectation error, where $\gamma>0$ is fixed in terms of the error and $\rho_\varepsilon$. [Different-set hitting, Theorem 15](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2016.34) · [Noise estimate, Theorem 4.2](https://arxiv.org/abs/1704.04745).

Here are details passing from bounded Fourier coefficients to the uniform estimate. Fix a positive target $c_0$ strictly below half the low-influence lower bound for four means at least $s/2$, choosing the error in that theorem smaller than half its leading term. Smooth the four factors with error below $c_0/4$. The total influence of each smoothed factor is at most $C/\gamma$ by Parseval, multiplying coefficients of degree $d$ by $(1-\gamma)^d$. Form a decision tree that, whenever a remaining coordinate has influence above the low-influence threshold in one of the four restricted factors, reveals the whole four-bit column there. Under each leaf, all unrevealed columns have their original independent law. Upon a reveal, the conditional expectation of the sum of total influences drops by at least the threshold. For each factor, the other-coordinate influences average to their old values under this conditioning and the revealed-coordinate influence disappears. Thus a fixed depth $r$, depending only on the displayed parameters, leaves at most $1/4$ probability of hitting the cutoff while irregular.

If all nonempty coefficients of each factor up to degree $r$ have magnitude at most $\tau$, conditioning on at most $r$ bits changes its mean by at most $\tau(1+\sqrt3)^r$. Indeed the individual standardized bits have absolute value at most $\sqrt3$, and only subsets of the fixed coordinates remain in the conditional expectation. The smoothed factors satisfy the same coefficient bound. Take $\tau$ small enough that their conditional means are at least $s/2$. On every regular leaf the low-influence theorem now gives fourfold expectation at least $2c_0$, with nonnegativity on all other leaves. Subtracting the smoothing error leaves a positive constant $c$ uniformly. This argument also applies when the four functions are different. For the cube take the two copies of $f_i$ on parallel sides and two copies of $f_j$. The weight of directions outside $\mathcal T$ with means at least $s$ is at most $\sqrt{\alpha+4\eta/c}$ by counting distinct pairs and charging repairs. Axes with smaller means contribute at most $s$ to $p'$, proving (2).

As one application, each axis may use its own group of permutations of the input copies. If the rule is invariant under that group and its smallest orbit on input copies has size $m_i$, then any nonempty $S$ of size at most $r$ has at least $m_i/r$ images. Their union contains the orbit of each point of $S$. The Fourier coefficients of those images agree, so Parseval bounds $|\widehat f_i(S)|$ by $\sqrt{r/m_i}$. If $m_i\to\infty$ in $\pi$-probability, (2) forces $p'\to0$ when $\eta,\alpha\to0$. There is no bound on the number of orbits, and the groups may differ arbitrarily between axes. The conclusion is stable under $o(1)$ average disagreement with such invariant rules: either apply (2) outside the exceptional approximation-error axes, using Cauchy–Schwarz to bound each coefficient error by the square root of the disagreement, or charge the resulting edge changes to the final repair.


## Common influential copies on high-density directions

For every fixed input gap $\varepsilon>0$ and output row gap $0<\delta<1/2$, there are constants $0<q<1,\theta,c<1$ and $M<\infty$ with the following property, uniformly in the number of copies and in all sufficiently large input dimensions. Define the set of high-density output directions and the influential copies for a direction by
$
 A=\{i:\mathbb E f_i\ge1/2+\delta\},\qquad
 I_i=\{a:\operatorname{Inf}_a(T_q f_i)\ge\theta\}.
$
Here $\operatorname{Inf}_a h=\mathbb E[\operatorname{Var}_a h]$ for the independent Bernoulli-$p$ copy coordinates, and $T_q$ multiplies every degree-$d$ Fourier coefficient by $q^d$. Each $I_i$ has size at most $M$. Whenever distinct $i,j\in A$ have disjoint $I_i,I_j$, the probability of producing all four edges on their labelled square is at least $c$.

In particular, with $\beta=\pi(A)>0$, there is a single list of at most $M$ input copies such that the total weight of high-density directions having no influential copy in the list is at most
$
                 \frac{\alpha+4\eta/c}{\beta}.
$
One can take the list $I_i$ of a high-density direction. Indeed the weighted measure of ordered pairs in $A^2$ with disjoint lists is at most $\alpha+4\eta/c$, charging diagonal pairs trivially and each full square to one of its four edits. Average over the first direction. This gives a common list for almost every high-density direction when $\beta$ stays positive and $\alpha,\eta$ vanish. In particular $\beta$ is bounded below if $p'$ stays above $1/2+2\delta$. The selected copies may also influence directions outside $A$. No pointwise approximation by a function of the selected copies is asserted.

### Proof of the pair bound

Let $b=\min(p,1-p)\ge1/4$. Use the uniform correlation bound for a single side versus its three partners proved above. The low-influence theorem for four functions gives $\kappa>0$ and $a>0$ for which four means at least $\delta/4$ and individual influences at most $a$ imply fourfold expectation at least $\kappa$. Fix $q<1$ sufficiently close to one that replacing each of the four factors by $T_q f$ changes the overall expectation by at most $\kappa\delta^2/8$. This order of choices is possible because the smoothing estimate only requires the single-side correlation bound. All four smoothed factors $h$ have total influence at most $L=\sup_{d\ge1}d q^{2d}$, by Parseval.

For a direction $i$, start a decision tree for its two copies of $h_i=T_q f_i$ on the parallel sides. At each node, if either factor has a remaining coordinate of influence greater than $a$, reveal the two bits of that column and continue. Stop at depth $D$ or when both factors have all influences at most $a$. Ties may be settled deterministically. Revealing a coordinate reduces the expected sum of the two total influences by at least $a$, because each factor loses that coordinate's influence and the expectations of its other influences are preserved. This identity uses the separate bit marginals of the pair and the independence of future copy columns. The probability of reaching an irregular cutoff leaf is at most $2L/(aD)$. Choose $D$ large enough to make this at most $\delta/4$.

Write $P_i$ for all coordinates ever queried anywhere in this tree. It has size at most $B=1+4+\cdots+4^{D-1}$. If a coordinate is queried at a node then its unconditional influence on $h_i$ is at least $a b^D$. In fact the conditional influence there is the influence in a restriction of the single side to its previously queried bits. This specified single-side assignment has marginal probability at least $b^D$, even when the corresponding pair assignment has much smaller joint probability. Averaging the restricted influences gives the unconditional influence. In particular $P_i\subseteq I_i$ once $\theta<a b^D$.

Suppose $I_i$ and $I_j$ are disjoint. The trees for $i$ and $j$ then use disjoint sets of columns even across alternative branches, so the pairs of private leaf transcripts are independent. For direction $i$, each of its two leaf means is in $[0,1]$ and has expectation at least $1/2+\delta$. The probability both means are at least $\delta/2$ is at least
$
        1-\frac{2(1/2-\delta)}{1-\delta/2}\ \ge\ 3\delta/2 .
$
Subtracting the irregular cutoff probability leaves probability at least $\delta$ of a regular leaf with both means at least $\delta/2$. The same holds for $j$.

Average $h_i$ over every coordinate of the other tree's set $P_j$, and $h_j$ over $P_i$, using independent Bernoulli-$p$ bits for the averaging. Call the resulting factors $\widetilde h_i,\widetilde h_j$. By Fourier Parseval,
$
 \|h_i-\widetilde h_i\|_2^2
 \le\sum_{a'\in P_j}\operatorname{Inf}_{a'}h_i
 \le B\theta ,
$
and likewise for $j$. The fourfold expectation changes by at most $4\sqrt{B\theta}$. On each private leaf the change of a single-side mean is at most $b^{-D}\sqrt{B\theta}$, by its fixed single-side assignment. Averaging over the foreign coordinates also preserves the upper bounds for the remaining influences at every regular leaf, by Jensen applied to the discrete derivatives. Choose $\theta>0$ small enough that the leaf mean changes are at most $\delta/4$, the product error is at most $\kappa\delta^2/8$, and the head inclusion above holds. Parseval gives $M=\lceil L/\theta\rceil$.

Now reveal the complete four-bit columns queried along the two private paths. The averaged factors ignore the newly revealed foreign coordinates. Conditional on the leaf transcripts and these additional values, the as-yet unqueried columns retain their original independent joint law. With probability at least $\delta^2$ both private leaves are regular and have large means, and the four averaged factors on the remaining columns meet the hypotheses for the lower bound $\kappa$. They are nonnegative everywhere. Subtracting the two global approximation errors gives the pair claim, for example with $c=\kappa\delta^2/2$.

A bounded-degree formulation follows for the *same* common list. If $\operatorname{Inf}_a(T_q f_i)\ge\theta$, then for a fixed $d_0$ such that $q^{2(d_0+1)}\le\theta/2$, one has
$
 \sum_{\substack{S\ni a\\1\le |S|\le d_0}}\widehat f_i(S)^2\ge\theta/2.
$
Thus one of the common list's copies carries appreciable low-order influence for each covered direction. This statement concerns the sum of squares of coefficients involving that copy.

The three-copy replay also enumerates all pairs of high-density rules under three labelled square laws. It checks that disjoint actual dependence gives exactly independent parallel-pair acceptances. These finite tests cover the direct disjoint-support case. The smoothed-influence assertions follow from the decision-tree argument above.
