# A positive path mixture with the exact pivot list of a matching board

For every sufficiently large integer $k$, there are finite integer dimensions $m,n\ge k$ and a positive probability mixture of length-$k$ holding products using **exactly the triangular pivot list of the $m$-by-$n$ matching recurrence**, whose numerator has at least $c k\log k$ simple zeros strictly inside $|u|<1$. Its reduced denominator has all $M=k(k+1)/2$ distinct simple pivot poles and its numerator has degree $M-k$. All probabilities and scales can be rational. The supports and probabilities in this mixture are freely chosen. The construction neither realizes the admissible trajectories of the matching death queue nor prescribes its transition probabilities.

The W24 coordinator proposed upgrading the [generic holding obstruction](GENERIC_HOLDING_LOG_OBSTRUCTION.md) by centering groups of triangular grid levels around each model scale so that the first-order logarithmic errors cancel. The selection, error estimates, and passage to an actual finite board follow below.

## Geometrically separated model paths

Put $q=32$, $s_0=32/\lfloor k^{1/4}\rfloor$, $s_b=q^{2b}s_0$ for $0\le b\le J=\lfloor\log_{q^2}(1/(8s_0))\rfloor$. Thus $32k^{-1/4}\le s_b\le1/8$ and $J\sim(\log k)/(4\log(q^2))$. Write $a_b=1/(1+s_b)$ and $x=1-u$. Start with the positive mixture proportional to
$$
 \sum_{b=0}^J \left(\frac{\sqrt{s_b}}{x+s_b}\right)^k
 =\sum_{b=0}^J\left(\frac{\sqrt{s_b}}{1+s_b}\right)^k(1-a_bu)^{-k}.
$$
The probabilities obtained by normalizing at zero are rational since their common factor $s_0^{k/2}$ cancels.

Recall the contour calculation from the generic obstruction. At consecutive scales $b,b+1$, set $x=qs_b z$ and $v=(z+q)/(1+qz)$. After dividing by the nonzero contribution of path $b+1$, the two main terms are $1+v^k$. For each $\omega^k=-1$ with $|\arg\omega|\le\pi/3$, the circle $|v-\omega|=1/(4k)$ has $|1+v^k|\ge1/6$. On its disk, $1/2\le|z|\le2$, $\Re z>1/4$, and the whole disk maps strictly inside $|u|<1$. The sum of the absolute values of the other normalized paths is bounded there by $2(3/q)^k/(1-q^{-k})<1/100$ for $k\ge4$. Indeed the path at relative index $d$ has normalized modulus at most $(3q^d)^k$ for $d\le-1$ and $(2q^{1-d})^k$ for $d\ge2$. Also $|v|^k\le(1+1/(4k))^k\le4/3$. These bounds allow a simultaneous small multiplicative error in *every* individual path. The contours are disjoint within each scale pair, and the $x$-modulus bands $[qs_b/2,2qs_b]$ are disjoint for different pairs.

## A centered selection of actual pivot cells in the dilute limit

At fixed $k$, the limiting pivot for cell $(i,j)$ with $0\le j<i\le k$ as $m,n\to\infty$ is $\ell/k$ for $\ell=i-j$. Level $\ell$ has $k-\ell+1$ distinct cells. For $s=s_b$ and $a=1/(1+s)$ we select $k$ cells with limiting levels $\beta_h$ such that
$$
 \left|\sum_{h=1}^k(\beta_h-a)\right|\le\frac1{2k},
 \qquad |\beta_h-a|\le\frac6{ks}.
$$
Let $L=\lfloor ka\rfloor$, $H=\lceil4/s\rceil$. Make $\lfloor k/2\rfloor$ pairs of offsets $(-r,r)$ by cycling $r$ through $1,\ldots,H$. Add one zero offset for odd $k$. Their sum is zero and each offset occurs at most $ks/8+1$ times. Starting with the resulting $k$ integer levels $L+\text{offset}$, shift precisely the nearest integer to $k(ka-L)$ of them upwards by one. This lies between zero and $k$. The new levels give the displayed centering estimate, their distances from $ka$ are at most $H+1\le6/s$, and their individual multiplicities are at most $ks/4+2$.

There are enough available cells at every selected level. In fact $1-a\ge 8s/9$ and $ks^4\ge32^4$, so in particular $ks^2\ge32$, $ks\ge8$. For $|\ell-ka|\le6/s$ we have $k-\ell+1\ge(8/9)ks-6/s>ks/2\ge ks/4+2$; also $1\le\ell<k$ for all sufficiently large $k$. Distinct groups use disjoint levels: for adjacent $s,s'=q^2s$, their center separation is $(s'-s)/[(1+s)(1+s')]\ge(8/9)^2(q^2-1)s$, whereas the combined half-width in pivot units is at most $12/(ks)\le3s/8$. Select distinct individual cells up to the required multiplicities.

## Uniform product approximation and survival of the zeros

For any $|u|\le1$, put $w=u/(1-au)$, so $|w|\le(1+s)/s\le2/s$. Replacing the $k$ copies of $a$ by the selected limiting levels $\beta_h$ multiplies that path by $B(u)=\prod_h(1-w(\beta_h-a))^{-1}$. Each $|w(\beta_h-a)|\le12/(ks^2)\le1/2$. The logarithmic series and the bound $|{-\log(1-v)}-v|\le|v|^2$ on this disk give
$$
 |\log B(u)|
 \le\frac1{ks}+\frac{144}{ks^4}
 \le\frac{145}{32^4}<\frac1{1000}.
$$
Here the logarithm is the sum of the convergent factor logarithms. In particular $|B-1|<1/500$, uniformly in all model groups. Preserve the initial rational probabilities. On each contour the entire sum, normalized by the original second main term, differs from $1+v^k$ by at most
$$
 \frac1{100}+\frac1{500}\left(1+\frac43+\frac1{100}\right)<\frac16 .
$$
Rouché now gives exactly one zero in each contour for the path mixture on the selected limiting cells, counted with multiplicity. There are at least $kJ/4$ such contours, and each lies strictly inside $|u|<1$.

## A finite board and every denominator pivot

For this fixed $k$ take integer $m=t$, $n=t^2$, with $t$ sufficiently large. The actual matching pivot in cell $(i,j)$ is
$$
 \alpha_{ij}(t)=\frac{(i-j)/k}{(1-j/t)(1-(k-i)/t^2)}
   =\frac{\ell}{k}\big(1+j/t+O_k(t^{-2})\big).
$$
Different $\ell$ differ at zeroth order; at fixed $\ell$, different cells have different $j$ and differ at first order. There are finitely many cells, so **all** the actual pivots are distinct for every sufficiently large $t$. This includes the single unit pivot at $(k,0)$. Replace each selected limiting cell with its actual pivot. Uniform convergence on the finitely many compact Rouché contours preserves their zero counts. Each selected pivot is used by exactly one path and is a genuine simple pole.

Group all unused actual pivots into further length-$k$ paths. A final group of $1\le r<k$ new pivots is completed with $k-r$ distinct selected pivots; an empty group is omitted. Give these paths sufficiently small positive rational weights, then normalize all weights. No contour meets a possible pole, so the strictly positive contour gaps persist. Each unused pivot is now a pole of only its own new path. Each originally selected pivot has a nonzero residue that persists by continuity for sufficiently small new weights. Thus every one of the $M$ actual pivots is a simple pole of the final mixture. At infinity every length-$k$ path contributes to the coefficient of $u^{-k}$ with the same nonzero sign $(-1)^k$, so the reduced numerator degree is $M-k=k(k-1)/2$. All of the at least $kJ/4$ interior zeros remain simple. The need to use more than the exact pivot positions and positive path length bounds is therefore already visible on actual finite-board pivot lists.
