# One Ramsey graph with random induced statistics at the full forbidden order

The two-key field-separation theorem admits the following strengthening. For any positive diverging $\omega(k)$ there are graphs of orders $n=(1-o(1))(k/e)2^{k/2}$ with neither a clique nor an independent set of order $k$, binary adjacency rank at most $k\omega(k)$, and arbitrary-diagonal fitting rank at least $(1-o(1))n$ simultaneously over every odd-characteristic or characteristic-zero field, such that
$$
\chi^2(p_G,u_k)=\sum_H\frac{(p_G(H)-u_k(H))^2}{u_k(H)}=o(1).
$$
Here $p_G(H)$ is the proportion of all ordered injective $k$-tuples inducing the labeled graph $H$, and $u_k(H)=2^{-\binom k2}$. This is a statement about a **single deterministic graph** at the full forbidden order. Both forbidden patterns have zero mass under $p_G$. Cauchy–Schwarz gives full-distribution total variation $o(1)$; data processing gives the same TV and chi-square upper bounds for every smaller sample. The uniform multiplicative **upper** bound for every individual $k$-pattern is an additional ensemble statement in the preceding note.

We use the construction and attributions in [two-key-full-order.md](two-key-full-order.md). Within a layer use $m=3k$ binary hyperbolic planes; in the two independent dot-product tables for a layer pair take $L\ge4k$ in addition to the tensor-rank dimension requirement there. Both are constant-factor changes in the binary-rank budget. Keep the number $b$ of layers and the rank accuracy fixed until the final diagonal selection. The simpler [three-quarter-order proof](two-key-local-statistics.md) also supplies the conditional interior Gram estimate used below. The present estimate gains the rest of the range by revealing only those evaluations that the first tuple used.

## Shared labels and anchored keys

In the original unaltered graph on $n_0=bq^2$ vertices, take independent uniform injective ordered $k$-tuples $X,Y$, condition on their positions, and put $v=|X\cap Y|$. Expose the interior labels on $X$. In each interlayer panel expose the two complete key maps and all key **vectors**, but for each full vertex label in $X$, expose only its evaluations on the opposite keys used by $X$. Do this for both independent tables $U,V$ of each panel. This determines the pattern on $X$. The remaining edges of $Y$ with a fresh endpoint must have a specified pattern to match it; there are $\binom k2-\binom v2$ such edges. This count is valid even if the two orderings of their common vertices differ.

On a panel write $a,c$ for the two sizes of $Y$ and $h,e$ for the numbers of distinct keys they use. Put $j=a-h,l=c-e$. Call a key on either side **anchored** when it is used on that side by $Y$, none of its $Y$ vertices belong to the overlap, and it is also used by $X$ on that side. Write $x,y$ for the two counts. Each of these keys is visited by some vertex in $X\setminus Y$ on the same side. In particular $x+y\le k-v$, and $j+x\le a,\ l+y\le c$.

Temporarily regard each available old or fresh evaluation as an independent uniform bit. In an occupied cell with fixed left and right keys, let $o,p$ count old vertices and $f,g$ fresh vertices on the two sides. When $o,p>0$ the old evaluation bits at both ends were exposed. On the required edge coordinates the rank is $f+g$, so the change in deficiency relative to all-fresh rank is $o+p-1-op\le0$. When $o>0,p=0$, if the right key is anchored the same calculation gives $o-1$ extra deficiency. If it is not anchored, **none** of the $o$ old evaluations at that right key was exposed, so all row bits and the fresh column bits in the cell are available and there is no increase. The symmetric argument applies to $p>0,o=0$. With no old vertices the deficiency is the ordinary complete-bipartite XOR deficiency. Summing all cells, whose all-fresh deficiencies total $jl$, gives
$$
D\le jl+jy+lx\le(j+x)(l+y).
$$
Indeed the sum of old-row repeats across row keys is at most $j$, contributing once per anchored column key; the column repeats are bounded by $l$. A second bound useful at small overlaps is $D\le jl+v(x+y)$.

The actual evaluation bits satisfy these uniform upper bounds up to an explicitly integrable multiplicative factor. Conditional on both tuples' key identities, the union of their selected distinct column key vectors has at most $2k$ independent uniform labels in $\mathbb F_2^L$. If this list loses $d$ ranks, evaluations of a fresh full vector have density inflation at most $2^d$ on the requested coordinates. For an old full vector, after revealing its evaluations on the $X$ keys, the new evaluations on the remaining keys have the same upper inflation: the relative rank defect after quotienting by the already exposed span is at most $d$. Conditional on all exposed evaluation values each full vector is uniform on its own affine subspace; their conditional laws are independent. Thus per table the rank defect costs at most $2^{kd}$. Summing the kernel-space bound $\Pr(d\ge i)\le C2^{-i(L-2k+i)}$ gives $\mathbb E2^{kd}=1+O(2^{-k})$ for $L\ge4k$. The companion table is independent. For a layer interior the conditional old-span and affine-complement estimates in the previous note give the same averaged upper inflation. These factors do not depend on the target pattern on $X$; their expectations given key identities can be multiplied across independent tables and interiors.

## Cost of anchoring a key

First consider iid key maps to $Q$ names, with $Q\ge2^{k/4}k^{1/3}$ as in the two-key theorem. A specified equality partition of the two lists on $Y$ costs at most $Q^{-j-l}$. Conditional on it and its actual distinct names, a selected set of $x+y$ anchored keys must each be hit by a specified witness in $X\setminus Y$. Distinct keys need distinct witnesses on their side, and these independent positions cost another $Q^{-x-y}$. Summing over partitions, selected keys and witness injections uses at most $k^{2T}$ choices for fixed $j,l,x,y$, with $T=j+l+x+y$: successively merge two classes for each ordinary repeat and specify a key and its witness for each anchor. Inequalities on the other keys can be dropped for this estimate. In balanced panels sample the union of the two tuples' positions on each side, at most $2k$ positions, as iid underlying positions conditioned on being distinct. The correction factor is $1+O(k^2/q^2)$ per side. All these bounds are pointwise in the tuple positions.

For a single panel $T\le a+c\le k$ and
$$
2^D Q^{-T}\le 2^{-(k-T)T/4}k^{-T/3}.
$$
For all panels combined, ignoring the negative exponent entirely bounds the relative density inflation by $k^{C'_b k}$ for a fixed $C'_b$. Two refinements suffice near the ends of the overlap range.

* If $v\le k/8$, first fix the ordinary partitions on $Y$. Enumerating anchor witnesses with the upper deficiency $jl+v(x+y)$ costs at most $1+o(1/k)$ beyond $2^{jl}$: for $x+y=z>0$ sum $(z+1)(k^2 2^v/Q)^z$. Average $2^{jl}$ by the finite key-collision estimate in the full-order construction. Thus every panel has relative inflation $1+O(1/k)$.
* If $k-v\le C_b\log_2 k$, use the augmented count above. For $0<T\le k-16\log_2 k$ the $k^{2T}$ choices times $2^D Q^{-T}$ give at most $k^{-2T}$, up to the polynomial number of decompositions of $T$ into four parts. For larger $T$, $h+e=a+c-(T-x-y)\le16\log_2 k+x+y=O_b(\log k)$. The number of ordinary equality partitions is consequently at most $(C''_b\log k)^k$ using class labels. The anchor choices and witness injections cost at most $k^{2(x+y)}=2^{O_b((\log k)^2)}$. The remaining $k^{-T/3}$ beats both counts and their polynomial sum. Thus again the density inflation per panel is $1+O_b(1/k)$.

## Sum over intersections

Put $K=\binom k2$ and $B_v=\Pr(|X\cap Y|=v)2^{\binom v2}$. The preceding bounds say that for a fixed overlap pattern the scaled matching probability is at most $2^{\binom v2}$ times the relative density inflation. In the middle range one may use $k^{C'_b k}$, and in the two end ranges the factor is $1+O_b(1/k)$. The term at $v=0$ therefore contributes at most $1+o(1)$.

For $1\le v\le k/8$, use $\Pr(|X\cap Y|=v)\le(2k^2/n_0)^v$. Then $B_v\le2^{-\Omega(kv)}$. For $k/8\le v\le k-C_b\log_2 k$, the same bound gives
$$
\log_2 B_v\le-v(k-v)/2+O(v\log k).
$$
Choose the constant $C_b$ large enough to absorb the full $C'_b k\log k$, with an exponentially small remainder. This choice is permitted in the near-full calculation above.

For $v=k-d$ with $d\le C_b\log_2 k$ use the exact hypergeometric formula. Its $d=0$ term is
$$
 B_k=\frac{2^K}{\binom{n_0}k}\sim \sqrt{2\pi k}\,2^{-k/2},
$$
since the square-floor rounding of $n_0=bq^2$ gives relative error $o(1/k)$ from $(k/e)2^{k/2}$. The ratio to that endpoint is
$$
\frac{B_{k-d}}{B_k}
=\binom kd\binom{n_0-k}{d}2^{-kd+d(d+1)/2}
\le [k n_0\,2^{-k+(d+1)/2}]^d.
$$
The bracket tends to zero exponentially uniformly in this range. All positive-overlap contributions sum to $o(1)$.

Thus $2^K\Pr(G[X]=G[Y])\le1+o(1)$ before alteration. By independence of the two sampled tuples given $G$, this is $1+\mathbb E_G\chi^2(p_G,u_k)$. Markov, the simultaneous rank estimate and the high-probability bound $n_0/k^{5/4}$ on the number of bad $k$-sets can be imposed together. Delete at most this many vertices, then trim to $n_1=n_0-\lceil n_0/k^{5/4}\rceil$. The pattern density ratios under deletion are at most $(n_0)_k/(n_1)_k=1+o(1)$ uniformly and so their squared sum increases by at most a $1+o(1)$ factor. The field-rank conclusions persist by the same restriction argument as before. Finally diagonalize over $b$ and the field-rank accuracy slowly enough for the divergence and probability errors also to tend to zero. This proves the stated full-order result. Its asymptotic claims are paper proofs. The native Lean gate and the separate finite numerical audits have narrower scopes.
