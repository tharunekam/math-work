# Effective finite covers and signed densities

Write $\mu$ for the limiting totient-ratio measure on $[0,1]$ and $S(x,h)=\mu([x-h,x+h])/h$. The finite-cover argument applies to the class
\[
  0<\liminf_{h\downarrow0} S(x,h)
    \le \limsup_{h\downarrow0} S(x,h)<\infty.
\]
For every $x$ in this class, the conditional plain Kolmogorov complexity of the first $k$ binary digits satisfies
\[
  C(x{\upharpoonright}k\mid k)\le k-\log_2 k+O_x(1)
\]
for every sufficiently large $k$. This includes points where the one-sided derivatives fail to exist. All constants below may be absorbed by increasing the index of a uniform class.

## From the full law to the finite arithmetic conditions

Fix $x$ with finite upper symmetric density $U$, increasing $U$ to a positive finite bound on $S(x,h)$ for all small $h$. For a squarefree $d\ge2$, require exactly its prime pattern through $d^2$. Its probability is $M(d^2)/\varphi(d)\gg1/(d\log(2d))$ by Mertens' theorem. Independently the mean subsequent loss is at most $\sum_{q>d^2}q^{-2}\le d^{-2}$, so at least half that mass lands in $[r_d-2/d^2,r_d]$. If $r_d$ is close to $x$, apply the density bound at radius $|r_d-x|+2/d^2$. For all sufficiently large $d$ this forces $|r_d-x|\gg_U1/(d\log(2d))$. Values outside a fixed neighborhood already satisfy that inequality. At an attained $r_d$ the same fixed pattern through a variable cutoff $Y$ puts mass $\gg_d1/\log Y$ in a radius-$2/Y$ ball for every large $Y$, contradicting finite upper density. Hence the finitely many small $d$, including $1$, can be absorbed by adjusting the constant.

For the lower density choose $Y=Z^3$, $h=1/Z$, and $R$ the finite ratio using primes $p<Y$. The difference $R-X$ from the limiting product $X$ is nonnegative and has expectation $O(Z^{-3})$ by the sum over all integers $q\ge Y$ of $q^{-2}$. Thus
\[
  \Pr(|R-x|\le 2/Z)\ge \mu([x-1/Z,x+1/Z])-O(Z^{-2}).
\]
Positive lower symmetric density supplies a uniform lower bound $1/(n Z)$ for every large $Z$ after fixing an integer $n$ depending on $x$. The proof requires neither a derivative nor an estimate for the conditional tail.

## Counting a computable family of cells

Let $t=2^k$ and choose the first prime $Z\ge 10t$. It is at most $21t$. For the cell $I=[i/t,(i+1)/t]$, $0\le i<t$, test the following two conditions.

1. The cell contains a common point $u$ satisfying $|r_d-u|\ge 1/(n d\lceil\log_2(2d)\rceil)$ simultaneously for every squarefree $d\le\lceil\sqrt Z\rceil$.
2. Its closed $2/Z$ enlargement has mass at least $1/(nZ)$ under $R$.

Both conditions are decidable by finite rational comparisons. In the first one, delete the union of finitely many open rational intervals from $I$, retaining rational endpoints. The second is a finite sum of rational pattern probabilities. Since $\log(2d)\le\lceil\log_2(2d)\rceil\le (2/\log 2)\log(2d)$ for natural $\log$, one suitable fixed index works for every large $k$ at any prescribed $x$ in the displayed density class.

Every atom in the enlarged cell has distance at most $1/t+2/Z\le23/Z$ from its witness. In the critical-gauge estimate, all separation tests are used only at products $d<\sqrt Z$. The truncated rational tests give a fixed multiple of the same separation there, exceeding $46/Z$ eventually. The same prefix, conditioning and large-bin estimates apply at radius $23/Z$ and terminal prime cutoff $Y=Z^3$, since all bin moment bounds are uniform under truncation. Therefore the union of all accepted enlargements has prefix mass $O_n(1/\log Z)$. Every point belongs to at most two enlargements, as $4/Z<1/t$. Their number is consequently $O_n(2^k/k)$.

For a fixed $n$, a plain decoding machine given $k$ computes the accepted indices in order and decodes the rank of $i$ in $\lceil\log_2 N_k\rceil$ bits when their number $N_k$ is positive. The machine need not know any counting constant. Every $k$-bit representation at a shared dyadic endpoint corresponds to a closed cell containing that endpoint. This proves the complexity bound.

## A named class beyond Kurtz randomness

Insert zeros at the binary positions $2^{2^l}$, $l=0,1,2,\ldots$, in a Martin-Löf random free sequence. Every resulting $x$ lies in the effectively closed null set imposing those prescribed zeros, hence fails Kurtz randomness. Set $k_j=2^j$, and let $m_j$ be the free prefix length. Here $k_j-m_j=O(\log j)$. There are at most $2^{m_j-\lceil2\log_2 j\rceil}$ free strings with plain complexity less than $m_j-\lceil2\log_2 j\rceil$ conditional on $k_j$. These uniformly enumerable bad cylinders have summable measure with a computable tail bound. Thus every Martin-Löf random filling eventually has complexity at least $m_j-\lceil2\log_2 j\rceil$ along this subsequence. Extracting the free bits from the filled prefix given $k_j$ takes a fixed program, so
\[
  C(x{\upharpoonright}k_j\mid k_j)\ge k_j-O(\log j).
\]
This rules out the upper bound $k_j-j+O_x(1)$. For each such individual $x$, either its upper symmetric density is infinite or its lower symmetric density vanishes. When the upper density is finite, both one-sided densities tend to zero on the same subsequence, since each is nonnegative and bounded by $S(x,h)$. A particular example is obtained by filling the free digits with the halting probability of any fixed universal prefix-free machine. [Downey, Hirschfeldt, Miller and Nies](https://www.math.uchicago.edu/~drh/Papers/Papers/omega.pdf) The block estimate below proves a zero derivative at every such sparse encoding.

A weaker general fact applies to every Kurtz-random point. The continuous CDF of the totient-ratio law is computable: finite prefix laws approximate bounded Lipschitz integrals effectively by the explicit tail bound, and one can sandwich an interval indicator with computable ramps, searching until the bounds agree to the requested tolerance. Continuity makes the search terminate at computable inputs, uniformly from names for the point and the tolerance. For rational scales tending to zero, sets defined by a common positive lower bound on all subsequent symmetric slopes are effectively closed. Singularity makes each such closed set Lebesgue null. A Kurtz-random point avoids each of them, so its lower symmetric density vanishes. At a computably random point the ordinary derivative of this computable nondecreasing CDF exists by Brattka, Miller and Nies, and therefore equals zero. These are applications of general computable analysis. [Brattka, Miller and Nies](https://arxiv.org/abs/1104.4465) · [Definition of Kurtz randomness](https://www.sciencedirect.com/science/article/pii/S0304397504002117)

## Each sign separately

A positive finite lower and upper density on the right alone gives the same complexity bound. For $r_d>x$, set $\delta=r_d-x$ and choose $Y=\max(d,\lceil4/\delta\rceil)$. The exact pattern $d$ through $Y$ has mass $\gg1/(d\log(2Y))$. At least half stays in $[r_d-\delta/2,r_d]\subset[x,x+\delta]$. A bound $U\delta$ on this right-window mass gives $\delta\gg_U1/(d\log(2d))$. For $\delta\ge1/d$ the result is immediate, and otherwise one inverts $\delta\log(4/\delta)\gg_U1/d$. The one-sided separation test allows $r_d\le u$ at a witness $u$; only $r_d>u$ imposes the arithmetic gap.

Let $h=2^{-k}$. A lower right mass bound $\ell h$ and upper bound $Uh$ imply mass $\gg h$ in $[x+2h,x+B h]$ for a fixed integer $B$ satisfying $B\ell>2U+1$. The cutoff $Y=h^{-3}$ transfers this to prefix mass in $[x+2h,x+(B+1)h]$. For the cell $I$ containing $x$, the computable enlarged interval $[\sup I+h,\sup I+(B+1)h]$ contains this entire window and lies above every possible witness in $I$. Thus any atom counted for an accepted cell lies strictly above its witness, and so does every preceding ratio. This suffices for the original stopped-path argument with just the one-sided separation. Multiplicity is $O_B(1)$. Fixed constants are handled by enlarging a common integer index.

A finite upper left density gives two-sided separation with an extra logarithm. For $r_d<x$, the exact pattern at $Y=\max(d,\lceil4/(x-r_d)\rceil)$ retains at least half its conditional mass within distance $(x-r_d)/2$ below $r_d$, yielding the same single logarithm using a left ball of radius $2(x-r_d)$. For $r_d=x$ the left upper density is infinite, by letting the cutoff of that fixed pattern tend to infinity. For $r_d=x+\delta$, it suffices to treat $\delta\le x/(8d)$. For every prime $r_d/(3\delta)\le p\le r_d/(2\delta)$ we have $p>d$ and $x-2\delta\le r_{dp}\le x-\delta$. The cutoff $Y=\lceil8/\delta\rceil$ exceeds $p$ and $d$. At least half of each exact pattern $dp$ then lands in $[x-3\delta,x-\delta]$. These patterns are disjoint. Their individual weights are $M(Y)/(\varphi(d)(p-1))$. The fixed-ratio PNT gives $\sum_p1/(p-1)\gg_x1/\log(1/\delta)$ and Mertens gives $M(Y)\gg1/\log(1/\delta)$. For small $\delta$, the left upper density bound forces $\delta\log^2(4/\delta)\gg_{x,U}1/d$, hence $\delta\gg_{x,U}1/[d\log^2(2d)]$. The inversion follows by testing a sufficiently small constant times the right-hand side in the increasing function $\delta\mapsto\delta\log^2(4/\delta)$ near zero. Gaps already bounded below by $x/(8d)$ satisfy this bound immediately.

Thus finite upper left density gives the two-sided arithmetic separation at exponent two, and positive lower left density gives the requisite finite mass by the cubic terminal cutoff. The stopping inequality becomes $p\ll d\log^3(2d)$, covered by the fixed-power dense-prefix lemma. The same quantitative compression bound holds for either one-sided lower/upper density class separately.

## An unconditional sequence of scales for random fillings

The sparse prescribed zeros also give arithmetic separation at every Martin-Löf random filling without any density hypothesis. Let $\nu$ be the pushforward of fair bits under that insertion. A dyadic cell of level $k$ has mass at most $2^{-k+s(k)}$, where the number of pinned positions satisfies $2^{s(k)}\ll\log(2k)$. Covering a short interval $I$ by at most two dyadic cells of length comparable to $|I|$ gives
\[
   \nu(I)\ll |I|\log\log(e^e/|I|).
\]
Consequently the intervals $|x-r_d|<1/[d\log^3(2d)]$ have a computably summable total probability, bounded by a constant times $\sum_{d\ge2}\log\log(3d)/(d\log^3(2d))$. Their preimages under insertion are uniformly effectively open. The effective Borel–Cantelli lemma ensures that a Martin-Löf random filling belongs to only finitely many. The resulting $x$ is irrational, since the free sequence is a computable subsequence of its digits and could be recovered computably from any rational filling. Thus, after adjusting a point-dependent constant, all $d$ satisfy the two-sided logarithm-cubed separation.

Use the same finite separation index and $Y=h^{-3}$. At any scale $h=2^{-k}$ with $\mu([x-h,x+h])\ge h/m$ for a fixed $m$, the cell containing $x$ passes the symmetric mass test with an index depending only on $x,m$. The stopped path now uses $p\ll d\log^4(2d)$, still a fixed-power case. At $k_j=2^j$ the compression bound contradicts the lower $k_j-O(\log j)$ for all sufficiently large $j$. Taking all positive integers $m$ gives, for every Martin-Löf random filling,
\[
  \lim_{j\to\infty}\frac{\mu([x-2^{-2^j},x+2^{-2^j}])}{2^{-2^j}}=0.
\]
Both signed half-window slopes vanish along this predetermined sequence, with no assumption on either upper density. The disjoint block estimate below extends this conclusion to every scale.


## Disjoint packing across a full block of scales

Let $D_n^4$ be the closed set with simultaneous arithmetic separation $|r_d-x|\ge1/(n d[\log(2d)]^4)$ at every squarefree $d$, and let $K=2^j$. The stopped-prefix estimate remains valid with this fixed exponent since it gives the prime threshold $p\ll_n d\log^5(2d)$. At resolution $2^{-K}$ the truncated finite version tests only $d\le\lceil2^{K/2}\rceil$. For any fixed $A$, it bounds prefix probability in the $A2^{-K}$-neighborhood of that finite separation set by $O_{n,A}(1/K)$. The terminal cutoff can be $Y=2^{6K}$. Replacing the prefix by the full law in a fixed enlargement costs $O(2^{-5K})$ by the tail mean and Markov.

For the class of centres in $D_n^4$ with $\mu(B(x,2^{-k}))\ge c\,2^{-k}$ for some $K\le k\le2K$, select disjoint witness balls largest first. As the radii lie in a finite range bounded away from zero, each scale takes only finitely many balls, and their fixed dilates cover all candidates. The union lies in the $2^{-K}$-neighborhood of $D_n^4$, so their radii sum to $O_{n,c}(1/K)$. For $g(h)=h\log(1/h)/[\log\log(1/h)]^{1+\epsilon}$ the total cost of the dilates is $O_{n,c,\epsilon}(1/[\log K]^{1+\epsilon})$. The sum over $K=2^j$ converges. Positive upper symmetric density supplies witnesses at infinitely many dyadic scales after reducing $c$ by a fixed factor. Outside the union of the $D_n^4$, every nonattained point is in infinitely many intervals of radius $1/[d\log^4(2d)]$ around $r_d$. The $g$-costs of those intervals are summable over all integers $d\ge2$. The attained set is countable. This proves $g$-nullity for the entire set of points with positive upper symmetric density. I also checked the more general statement in the paper at commit 75db73c1. If $g(h)=h w(\log(1/h))$ is a gauge, $w\ge1$ is eventually nondecreasing, and $\int^\infty w(t)t^{-2}\,dt<\infty$, the cost in block $K=2^j$ is $O(w(CK)/K)$ for a fixed $C$. This is summable by integrating over $[CK,2CK]$. The same integral implies $w(t)=O(t)$, so the total approximation cost outside the separation classes still converges. The required set relation is containment: points outside every class are attained or in the fixed-radius limsup. The converse would require testing arbitrarily small constant multiples. [Paper reviewed](https://github.com/tharunekam/math-work/commit/75db73c1238227b9e63ac629e969ed063a844a74)

For the effective version, use common $Y=2^{6K}$ and common finite rational separation test through $d\le\lceil2^{K/2}\rceil$ for the entire block. At each scale $h=2^{-k}$ accept cells $I$ with a separation witness and with fixed-enlargement prefix mass at least $c_jh$. Any cell containing a separated centre with $\mu(B(x,h))\ge2c_jh$ is accepted for large $j$, provided $c_jh\gg 2^{-6K}/h$. Select a largest-first disjoint subset of the accepted enlarged intervals. This is a finite algorithm on rationals. Every unselected interval meets an at-least-as-long selected one, so triples of the selected intervals cover the whole accepted set. Enlarge to fourfold open intervals to give uniformly effectively open events on the source bit space. Every atom in a selected interval lies at distance $O(2^{-K})$ of a finite-test witness. Since all selected intervals use a single prefix law, their lengths sum to $O_n(1/(Kc_j))$.

For the sparse filling measure each dilated selected interval of length $O(h)$ has probability $O(h\log(2K))$. Taking $c_j=(j+1)^{2+\epsilon}/2^j$ for a fixed rational $\epsilon>0$ gives a block-event probability $O_n((j+1)^{-1-\epsilon})$. Thresholds may be rounded upwards to computable rationals within an absolute factor. The error condition above holds uniformly, since $h\ge2^{-2K}$. Every Martin-Löf random free sequence eventually avoids the block events for each fixed separation index. Almost sure weak separation at these individual fillings was established above by effective Borel–Cantelli. Passing between consecutive dyadic scales by monotonicity of ball mass gives
\[
    \mu(B(x,h))\ll_{x,\epsilon}
       \frac{h[\log\log(1/h)]^{2+\epsilon}}{\log(1/h)}
        \quad (h\downarrow0).
\]
Consequently $F'(x)=0$ at every such non-Kurtz-random real. For ordinary Lebesgue random points the expanded interval mass is simply its length. The same proof takes $c_j=(j+1)^{1+\epsilon}/2^j$, giving exponent $1+\epsilon$ for Lebesgue-almost every point and each Martin-Löf random real with respect to Lebesgue measure.

The counterexample below shows why these pointwise conclusions for sparse random fillings require arithmetic input. Neither the block proof nor the Kolmogorov complexity bound decides a nonattained rational such as $1/10$. The explicit obstruction in the companion note isolates the interval information lost by the stopped-path relaxation.

## Why singularity alone gives no logarithmic deficiency rate

Here is a direct counterexample for general computable singular CDFs. Let $K$ be the same sparse fixed-zero class, viewed in $[0,1]$. Its first-violation binary words yield a computable collection of dyadic cells $I$ with disjoint interiors, covering $[0,1]\setminus K$ up to dyadic endpoints. Use the identity value on all cell endpoints and on $K$. On each cell of binary length $s$, introduce a subdivision accumulating at both endpoints. In normalized coordinates, on its left half take the points
\[
   u_l=\frac1{2(1+l/(s+1))},\qquad l=0,1,2,\ldots ,
\]
and reflect these in its right half. On each successive subinterval map its endpoints to themselves using a scaled copy of the usual Cantor staircase. This defines a continuous nondecreasing function $G$. On a cell of level $s$,
\[
  |G(y)-y|\le\frac1{s+1}\operatorname{dist}(y,\partial I),
\]
and the ratio in this inequality tends to zero as $y$ approaches either fixed endpoint, by the explicit subdivision spacings. For $x\in K$ and $y$ in any of these interiors, $|x-y|\ge\operatorname{dist}(y,\partial I)$. As $y\to x$, the levels $s$ tend to infinity except on finitely many fixed low-level cells, where only endpoint approach is possible. Thus $G'(x)=1$ for all interior $x\in K$. The map is computable by truncating the cell levels and endpoint subdivisions and approximating finitely many scaled Cantor functions; the sup-norm errors are bounded by the lengths of untouched intervals. Its Stieltjes measure is singular because its derivative is zero almost everywhere on the countable union of the subdivision interiors, which has full Lebesgue measure. Thus a computable singular CDF can have derivative one on this entire sparse-zero class. The totient conclusion uses additional counting information.
