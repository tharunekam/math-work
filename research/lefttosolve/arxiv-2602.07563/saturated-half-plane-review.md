# Independent review of the saturated half-plane result

Reviewed the 3,059-byte source **saturated-half-plane.md** at SHA-256 **5028f6aa77007210b4a3c9ce3e12eda1f6e215b6a73d6fd10be7f90e10742a89**. For an $m$-by-$k$ matrix, $m>k\ge1$, the matching-cost MGF has no zeros in $\Re z<m$ provided $(m/(m-k))^{k-1}\le2$. This includes the conjectured disk on this parameter range and its transpose. The ordinary mathematical proof passes review.

## Decomposition and endpoint

For a column of independent unit exponentials, on the event that row $r$ is the unique minimizer, use coordinates $(s,e_j)_{j\ne r}$ given by its minimum $s$ and the other entries' excesses. The joint density on this region is $e^{-ms}\prod_{j\ne r} e^{-e_j}$. Its mass is $1/m$. This is the product of a uniform row label, an independent rate-$m$ minimum, and $m-1$ conditional independent unit exponentials. Ties have probability zero. The columns are independent and every admissible matching uses every column. Thus $C=S+D$ with $S\sim\operatorname{Gamma}(k,\mathrm{rate}\ m)$ independent of the residual matrix and of its minimum matching cost $D$. Exactly one residual edge in each column is zero almost surely. Hence $D=0$ exactly when the labels are distinct, with probability $p=(m)_{\underline{k}}/m^k$.

Write $u=z/m$, $w=(1-u)^{-1}$ and let $u$ increase to $1$ along the reals. For $1\le d\le i\le k$, the coefficient $d(1/i-1/m)$ in the normalized queue multiplier is positive. Increasing induction in $i$ and then $d$ shows the previous-row term is bounded, so its quotient by the multiplier vanishes. The same-row term gives the ratio $i(i-d+1)/[d(m-i)]$ multiplying the limiting previous-$d$ term. From $Q_{i,0}=1$ this yields $\binom id(i/(m-i))^d$, including $d=i$. The terminal row sums to $(m/(m-k))^k$. Its prefactor after division by the gamma transform $w^k$ is $P_0=(m-1)_{\underline{k}}/m^k$. The cancellation $P_0/p=(m-k)/m$ leaves
$$
 E e^{mD}=p\left(\frac{m}{m-k}\right)^{k-1}.
$$
For $0\le u<1$ all transforms in the division are finite by the queue identity and its positive-real MGF identification. Monotone convergence applied to $e^{muD}$ justifies the endpoint limit and proves finiteness there without assuming it.

When $k\ge2$, duplicate row labels occur with positive probability. Then $D>0$ on an event of positive probability. Thus for every $\sigma<m$, $E[e^{\sigma D};D>0]<E[e^{mD};D>0]$. Positivity also gives absolute integrability for every complex $z$ with $\Re z<m$. The bound $|Ee^{zD}-p|<p$ follows when the displayed moment is at most $2p$, including equality. The residual transform has positive real part, and the independent gamma factor $(1-z/m)^{-k}$ is nonzero throughout that half-plane. For $k=1$, $D=0$ identically. None of these steps claims a new formal checker verdict.

## Exact limitation of the single-atom estimate

For $k\ge2,m>k$, the threshold for the stated certificate is exactly
$$
 m\ge\frac{k}{1-2^{-1/(k-1)}} = \frac{k(k-1)}{\log 2}+\frac{k}{2}+O(1).
$$
Indeed at a real $\sigma<m$ the difference $Ee^{\sigma D}-p$ equals $E[e^{\sigma D};D>0]$, without cancellation. Along $\sigma\uparrow m$ it increases to the exact endpoint above. If that endpoint exceeds $2p$, then the strict inequality $|Ee^{\sigma D}-p|<p$ fails for real $\sigma$ inside the desired disk sufficiently near $m$. The transform is positive at such real arguments.

Already at $z=0$, strict domination by the atom requires $p>1/2$. Since
$$
 p=\prod_{j=0}^{k-1}(1-j/m)\le \exp[-k(k-1)/(2m)],
$$
the certificate fails there for $m\le k(k-1)/(2\log2)$. Thus $m=o(k^2)$ cannot give a full-disk result by this single-atom bound as $k$ grows. For exact squares $m=k\ge2$ the independent gamma decomposition still holds, but the square terminal formula gives $F(ku)\sim[(k-1)!/k^{k-1}]w^{2k-1}$ on the real radius. Consequently the residual transform $F(ku)/w^k$ diverges at $u\uparrow1$. A uniform finite endpoint majorant for the zero atom cannot succeed there.
