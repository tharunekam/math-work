# Erdős 41 and high-order additive representation counts

The following three existence statements are equivalent.

1. There is an infinite ordinary B₃ sequence with $a_i\le Di^3$ for some finite $D$.
2. There is an infinite ordinary B₃ set $B$ and some fixed integer $h\ge7$ such that for every sufficiently large integer $m$, the ordered representation function satisfies $r_{h,B}(m)\asymp m^{h/3-1}$.
3. There is an infinite ordinary B₃ set $B$ and some fixed $h\ge7$ such that every sufficiently large $m$ has $\gg m^{1/3}$ representations as a sum of $h$ distinct sites, with the representations pairwise disjoint in their sites.

The unrestricted Erdős 41 assertion is equivalent to **nonexistence** in each formulation. In the forward construction the bounds in statements 2 and 3 hold for every sufficiently large fixed order $h$. The summands in the lower bounds can all be required to lie in $[d_h m,m]$ for some $d_h>0$. Constants in these statements are uniform in $m$. For the converse from statement 2, sum through $x$: there are at most $|B\cap[0,x]|^h$ ordered tuples in total, whereas $\sum_{x/2\le m\le x}r_{h,B}(m)\gg x^{h/3}$. From statement 3, count the disjoint summands of one target. Either lower bound on $|B\cap[0,x]|$ yields bounded cubic enumeration. The matching upper bound in statement 2 always holds for B₃ once $h\ge3$: choose $h-3$ sites freely up to $m$ and use at most six ordered presentations for the last triple.

Qualitative finite-order basis constructions are already known. For example, the earlier work on B_h sequences that are asymptotic bases establishes existence of representations at a fixed order. The conditions here require representation counts of the largest possible order of growth, or linearly many disjoint representations in the local rank scale. [Kiss and Sándor, Generalized asymptotic Sidon basis](https://www.sciencedirect.com/science/article/pii/S0012365X20303940).

## Making any bounded-cubic row aperiodic

Given an increasing B₃ sequence, put $b_i=4a_i+t_i$ with a tag $t_i\in\{0,1\}$. Any choice of the tags preserves strict increase and ordinary B₃. In an equality of three new terms the two tag sums are in $[0,3]$. Reducing modulo four gives equality as integers of the tag sums, hence equality of the old triple sums. The original B₃ property identifies the multisets of ranks. A bounded cubic input still has a bounded cubic output.

Here is one deterministic tag rule that works for all input budgets, without knowing $D$. At rank $i$ use the largest $k\ge1$ with $(k!)^2\le i$. Within each such stage and each old residue class modulo $k!$, give successive sites alternating tags zero and one, starting at zero each time. For every fixed reduced $h/q$ with $q\ge2$, this gives
$$
 \frac1n\sum_{i\le n} e(b_i h/q)=
 \frac{1+e(h/q)}2\ \frac1n\sum_{i\le n}e(4a_i h/q)+O_q(n^{-1/2}),
 \qquad e(x)=\exp(2\pi\mathrm i x).
$$
Once $q\mid k!$, the factor $e(4a_i h/q)$ is constant on each stage residue. Each residue has tag imbalance at most one, so the total error in that stage is at most $k!$ before normalization, also for the current partial stage. Summing earlier factorials costs $O(k!)=O(\sqrt n)$, and the finitely many pre-divisibility stages cost a constant depending on $q$. The limsup magnitude at any nonprincipal rational is therefore at most $|\cos(\pi h/q)|<1$.

For any cubic price, the elementary sixth-moment packing argument in [PrincipalPeakResidues.md](PrincipalPeakResidues.md) shows that if a sequence of prefix normalized Fourier magnitudes tends to one, some subsequence of angles is $o(n^{-3})$ from a fixed rational of bounded denominator. This part uses only the terminal diameter and B₃, independently of the numerical 51/50 shell. At that scale the normalized Fourier magnitudes at the angles and the rational differ by $o(1)$. The tag bound excludes every nonprincipal rational. Consequently for each $u>0$ there are $\rho<1$ and $n_0$ such that for all $n\ge n_0$ and $u/n^3\le\|\theta\|\le1/2$,
$$
 \left|n^{-1}\sum_{i\le n}e(b_i\theta)\right|\le\rho .
$$
The unmodified row already has this property if it obeys the prefix deadlines at price two. The deterministic transformation establishes it at an arbitrary finite starting price without using any fixed-price energy certificate.

## A uniform local limit

For any such aperiodic bounded-cubic B₃ row, let $\mu_n,\sigma_n^2$ be the mean and variance of a uniformly chosen site in its first $n$ ranks. For all $n$ above a single fixed threshold and uniformly in every lattice site $m$,
$$
 \sigma_n\sqrt h\,r_{h,n}(m)/n^h=
 \frac{1}{\sqrt{2\pi}}\exp\!\left[-\frac{(m-h\mu_n)^2}{2h\sigma_n^2}\right]
 +o_{h\to\infty}(1).
$$
Here $r_{h,n}$ counts ordered representations using the first $n$ sites. At price two the error and threshold are uniform across the whole family of finite rows by the effective spectral gap. In the general construction it suffices to apply the common statement to the tagged row.

## Fourier inversion with uniform constants

A B₃ set of $k$ sites in an interval of length $L$ satisfies $\binom{k+2}{3}\le3L+1$ by its distinct unordered triple sums. For the bound $a_n-a_1\le Dn^3$, for all large $n$ the interval of radius $n^3/1000$ about $\mu_n$ cannot contain half the row: otherwise at least $n^3/48$ triple sums would lie in an interval of length $6n^3/1000$. Hence $n^3/2000\le\sigma_n\le Dn^3$. The standardized third absolute moment is uniformly bounded because the diameter is at most $Dn^3$.

Let $\Phi_n(\theta)=n^{-1}\sum_j\exp(2\pi\mathrm i(a_j-\mu_n)\theta)$. Choose a fixed $u_0>0$ so small that $2\pi D u_0\le1/2$. By the aperiodicity property above (or directly by the principal-peak theorem at price two) there are a single $\rho<1$ and length threshold such that $|\Phi_n(\theta)|\le\rho$ whenever $u_0/n^3\le|\theta|\le1/2$. For $h\ge6$ the absolute contribution of this region to Fourier inversion after multiplying by $\sigma_n\sqrt h$ is bounded by
$$
 \sigma_n\sqrt h\,\rho^{h-6}\int_{-1/2}^{1/2}|\Phi_n(\theta)|^6\,d\theta
 \le 6D\sqrt h\,\rho^{h-6}.
$$
The last bound uses the exact B₃ sixth moment. This factor is essential for uniformity in $n$.

On the central arc put $v=2\pi\sigma_n\sqrt h\,\theta$. For two independent uniform sites $X,X'$, the identity $1-|\Phi_n|^2=\mathbb E[1-\cos(2\pi\theta(X-X'))]$ gives $|\Phi_n|^h\le\exp(-c v^2)$ with an absolute $c>0$. The choice of $u_0$ ensures the cosine argument lies in $[-1/2,1/2]$. For bounded $v$, centering, unit variance after standardization and the uniform third absolute moment give
$$
 \Phi_n(v/(2\pi\sigma_n\sqrt h))=1-\frac{v^2}{2h}+O(|v|^3 h^{-3/2}).
$$
Its $h$th power tends uniformly on every compact $v$-interval to $e^{-v^2/2}$. The rescaled central arc contains an interval of radius $c'\sqrt h$ by the lower bound on $\sigma_n$. Split the inversion integral into a fixed compact interval and its Gaussian-dominated tails. The additional phase for any $m$ has modulus one, giving a uniform error in $m$. The Fourier transform of the standard Gaussian supplies the formula.

## Uniformly many representations with different sites

Fix $h\ge7$ large enough that the error is less than half the standard Gaussian density at one. If $|m-h\mu_n|\le\sigma_n\sqrt h$, the formula gives $r_{h,n}(m)\ge c n^{h-3}$ with a constant depending on the fixed cubic budget and $h$. For an infinite row, $a_{\lfloor n/2\rfloor}-a_1\gg n^3$ by the finite triple-count bound above, so $\mu_n-a_1\asymp n^3$. Consecutive means differ by $(a_n-\mu_{n-1})/n=O(n^2)$. For every sufficiently large $m$ take the first $n$ with $h\mu_n\ge m$. This puts $m$ in the stated central window and gives $n\asymp_h m^{1/3}$ for a fixed nonnegative row. The threshold may depend on its initial translation.

The number of representations through one prescribed site is at most $6h n^{h-4}$. Choose its position, freely choose $h-4$ of the other sites, then use the B₃ bound of six ordered presentations for the remaining triple sum. The number with any repeated site is at most $6\binom h2 n^{h-4}$: prescribe equal positions, choose their common site, choose $h-5$ more, and use the same triple uniqueness. Therefore removing all repeated-site representations and all representations touching any $\epsilon n$ sites still leaves at least $(c/2)n^{h-3}$ for sufficiently small fixed $\epsilon>0$ and sufficiently large $n$. Apply this first to the lowest $\lfloor\epsilon n\rfloor$ ranks. The remaining sites are $\gg_h n^3\gg_h m$ by the triple-count bound, and are at most $m$ since the row is nonnegative. A greedy choice of disjoint supports discards at most $6h^2n^{h-4}$ representations at each step, proving the linear-in-rank packing assertion. The same argument absorbs $o(n)$ additional forbidden sites chosen separately for each target.


## One partition realizes every prescribed finite color pattern

Condition 1 is also equivalent to the following stronger existence statement. For any fixed sequence of positive probabilities $(p_j)_{j\ge1}$ summing to one, a single ordinary B₃ set admits a partition $B=\bigsqcup_{j\ge1} B_j$ with relative rank densities $p_j$. For every sufficiently high fixed order $h$ and every ordered word $w=(w_1,\ldots,w_h)$, each sufficiently large integer $m$ has $\asymp_{h,w,B} m^{h/3-1}$ ordered representations with the site in position $i$ belonging to $B_{w_i}$. In the lower bound all sites within a tuple are distinct and lie in $[d_h m,m]$. The representations contain a site-disjoint subfamily of size $\gg_{h,w,B} m^{1/3}$. The required order threshold is independent of the colors. The target threshold can depend on $h$ and $w$.

Start with the tagged row above and independently assign its sites colors with law $p$. For fixed $h,w,m$, use the proved family of at least $c_h n^{h-3}$ ordered distinct-site tuples in the first $n\asymp_{h,B}m^{1/3}$ ranks whose sites lie in the indicated physical interval. Select the family consisting of all such tuples, before revealing any colors. The expected number $X$ meeting the word is at least $c_h(\prod_{i=1}^h p_{w_i})n^{h-3}$, including when a color repeats, because the sites are distinct. Changing one site's color changes $X$ by at most $6h n^{h-4}$, the deterministic degree bound above. The bounded-differences inequality applied to those $n$ independent colors gives
$$
  \mathbb P(X<\tfrac12\mathbb E X)
   \le \exp\!\left(-\frac{(\mathbb E X)^2}{2n(6h n^{h-4})^2}\right)
   \le \exp(-c_{h,w,B} n).
$$
This is summable over all integer targets $m$. Borel–Cantelli and countable intersection handle all orders and all finite words in the same coloring. The strong law simultaneously gives each color its prescribed relative rank density. The same greedy degree bound as above extracts the claimed disjoint subfamily separately for each word and target. The unrestricted B₃ count bounds the colored counts from above. Conversely even the packing bound for just one fixed word of one fixed order gives the cubic lower bound on the counting function. In particular, one may take countably many disjoint asymptotic bases inside a globally B₃ set, each with optimal representation order of growth, while retaining these estimates for every mixed color word.
