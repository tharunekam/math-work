# Every cubic tangent point has exact separated five-vertex representations

Let $E_j$ be finite ordinary integer $B_3$ sets, $n_j=|E_j|\to\infty$, lying in translates of $[0,L_j]$ with $L_j\le D n_j^3$. Take an affine rescaling to $[0,1]$ and any weakly convergent subsequence of the uniform probability measures, with limit $\mu$ and compact support $K$. There exist a neighborhood $U$ of $K$ and constants $\sigma,\alpha,b>0$ depending on $\mu,D$ with this property.

For every $x\in U$ and every submeasure $\mu'\le\mu$ of mass at least $1-\alpha$, the support of $\mu'$ contains five points giving
\[
                          x=u_1+u_2+u_3-u_4-u_5 .
\]
The six points, including $x$, have all mutual distances greater than $\sigma$. The five points can also avoid any prescribed finite set. The signed sum of five sufficiently small, pairwise-separated neighborhoods of the five entries, using the corresponding restrictions of $\mu'$, has a continuous density positive at $x$. In particular one can find infinitely many representations through each fixed $x$ with disjoint sets of five supporting points, and a uniform lower density $b$ is available for the collection of separated representations. This conclusion applies to finite-density tangents as well as moving or stationary tangents of a putative cubic counterexample.

## The two point densities

Write $\nu_+=\mu*\mu$ and $\nu_-=\mu*\widetilde\mu$, where the tilde denotes reflection. Both have $L^2$ densities. Here is a direct argument using the integer shifts. For any nonzero $d$, the number of oriented rows $(P,Q)$ of unordered pairs, with doubles allowed and $\sum P-\sum Q=d$, is at most $n_j$. If $d$ is an old single gap every row has a shared entry, by comparing triples after adding the two endpoints. The shared vertex specifies the row. If $d$ is a nongap then distinct positive pairs have disjoint supports by the same triple comparison, giving at most $n_j$ rows again. At zero there are at most $n_j^2$ unordered rows. Allowing ordered entries in each pair multiplies the counts by at most four. For any interval the normalized four-variable difference measure hence has mass at most $4D$ times the interval length, plus $O(n_j^{-2})$ from the exceptional zero and integer endpoints. Passing to the weak limit gives a density bounded by $4D$ for $\nu_+*\widetilde\nu_+=\nu_-*\widetilde\nu_-$. For any smooth nonnegative probability mollifier $\varphi$, this implies
\[
                \|\nu_\pm*\varphi\|_2^2\le4D .
\]
Weak compactness in $L^2$ along an approximate identity yields the claimed densities $f_\pm$. In particular $\mu$ is nonatomic.

The function $G=f_+*\widetilde f_+$ is continuous by translation continuity in $L^2$, is nonnegative, and has $G(0)=\|f_+\|_2^2>0$. The unrestricted five-variable density $F=\mu*G$ is continuous and strictly positive at every point of $K$ because $\mu$ gives positive mass to its neighborhoods there. By compactness choose a neighborhood $U$ with compact closure and $b_0>0$ such that $F\ge b_0$ throughout $\overline U$.

## Removing collisions in physical space

For either pair orientation, the pushforward of any restriction of the product measure of its two variables has a density $g$ dominated by the corresponding $f_\pm$ (or its reflection). Uniformly over such restrictions, $\|g\|_2\to0$ when the mass of the restriction tends to zero. Indeed
\[
 \|g\|_2^2\le M\|g\|_1+\int_{\{f_\pm>M\}}f_\pm^2
\]
and the last integral tends to zero. Pair the other input variables into an unrestricted two-variable law and one probability measure. Young's inequality or Cauchy-Schwarz gives a continuous five-variable pushforward density with supremum at most $\|g\|_2\max(\|f_+\|_2,\|f_-\|_2)$ whenever that pair restriction is the only restriction.

The measure of any two-variable near-diagonal $|u-v|\le 4\sigma$ tends to zero as $\sigma\downarrow0$. Also $\sup_t\mu([t-4\sigma,t+4\sigma])\to0$ by compactness and non-atomicity. The preceding bound thus removes all the following contributions at a total uniform cost below $b_0/2$, after choosing first sufficiently small positive $\alpha,\sigma$.

* For each of the ten pairs of input variables, remove the event that their distance is at most $4\sigma$, pairing those two variables together for this estimate.
* For each input remove its occurrence in the measure $\mu-\mu'$, pairing it with an arbitrary second input. The product difference is bounded by the sum of the five one-variable replacements and each deleted mass is at most $\alpha$.
* With target center $x$ fixed remove, for each input, its occurrence in $[x-4\sigma,x+4\sigma]$. The estimate is uniform in the center.

A further finite forbidden set can be surrounded by neighborhoods with arbitrarily small total $\mu$-mass, since it is finite and $\mu$ is nonatomic. All its occurrences can be removed at cost less than $b_0/4$ by the same bound. For output values sufficiently close to $x$ the surviving, separated signed-sum pushforward therefore dominates $(b_0/4)$ times Lebesgue measure locally, restricted to $U$. This is a measure inequality; it does not require the entire distance-restricted pushforward to possess a continuous density.

Closed subsets of the compact space of five support points give compact images. The local measure inequality puts $x$ in the image of the remaining choices (with a margin in all pair distances). To obtain a single tuple of small neighborhoods with positive density, cover those remaining choices by finitely many product boxes, all input and target separation distances in each box greater than $2\sigma$. Box restrictions of $\mu'$ have a continuous signed-sum density by grouping two pairs with $L^2$ densities and convolving with the fifth measure. Their summed density dominates the locally positive pushforward. At least one box has strictly positive density at $x$. It contains an exact representation, using closures of slightly smaller separation margin if needed. Iterating with all previously used vertices declared forbidden gives the disjoint countable family.

## Consequence back on the integers

After replacing $U$ by a slightly smaller neighborhood of $K$, there are constants $\beta,\gamma>0$ with this property. For every fixed nondegenerate closed interval $I\subset U$, all sufficiently late dense clouds in the given convergent subsequence have the following guarantee even after arbitrarily deleting at most $\alpha n_j$ vertices (shrinking $\alpha$ by a constant factor if necessary). At least $\beta |I|L_j$ actual integer sites with normalized location in $I$ each have at least $\gamma n_j$ pairwise vertex-disjoint, six-distinct five-old representations. In every representation all six physical distances exceed $\sigma L_j$ pairwise, with $\sigma$ decreased by a fixed constant if needed.

For details, along any alleged contrary subsequence the surviving empirical measures, still divided by $n_j$, have a further weak limit $\mu'\le\mu$ of mass at least $1-\alpha$. Partition the interior of $I$ into finitely many open intervals of length below $\sigma$, ignoring their endpoints. For each interval fix a center in its closure. In the preceding removal proof forbid all inputs within $4\sigma$ of this center and all pairs of inputs within $4\sigma$ of one another. The measure of separated configurations with output in the interval is at least $(b_0/2)$ times its length. Relax every required separation to greater than $2\sigma$ to get an open event for weak convergence of the fivefold product. Summation over the partition gives $\gg_\mu |I|n_j^5$ separated ordered integer configurations. Targets are ordinary integers because the translation coefficient of a signed three-minus-two sum is one.

At any one site there are $O(n_j^2)$ ordered configurations since the two negative vertices specify the positive triple. The interval contains $O(|I|L_j)$ sites, and $n_j^3/18-O(n_j^2)\le L_j\le Dn_j^3$ by triple packing. Consequently $\gg_{\mu,D}|I|L_j$ sites have $\gg_{\mu,D}n_j^2$ configurations. For each site, summand ordering costs only a fixed factor. Each vertex is in $O(n_j)$ of the remaining distinct five-element supports: when positive it fixes a shift with at most $n_j$ pair rows, and when negative its partner fixes the positive triple. Greedy matching gives $\gg_{\mu,D}n_j$ vertex-disjoint configurations preserving all physical separations. The constants are independent of $I$; the onset can depend on $I$ and the convergent sequence. Applying the assertion to finer finite grids in turn allows interval sizes tending to zero sufficiently slowly.

Thus exact equalities of real tangent points persist after small mass loss, and the corresponding integer witnesses occur at many sites within every fixed interval in a full neighborhood of the tangent support. The proof does not imply five-old integer representations at the original integer vertices of a $B_3$ set.
