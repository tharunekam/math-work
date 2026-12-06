# Exact-color avoidance throughout the strip $c\le20m$

For every $3\le m<c\le20m$, an exact $c$-coloring of the countably infinite complete graph can avoid all infinite induced cliques with exactly $m$ colors. The [preceding theorem](./FIFTEEN.md) covers $c\le15m$. The separate all-$c$ family through $m=1564$ supplies those targets at every ratio. Here we prove the remaining band $m\ge1565$, $15m<c\le20m$. [Small-target result](../../affine-grid/direction-cycle/balanced-range-1564.md)

Use the residue-class screening proof for the preceding band with $K=20$. The first potentially missing primes are $23,29,31,37,41,43,47,53$. The first missing prime at least 59 belongs to the large-prime induction. At 59 the preceding product is $3{,}359{,}814{,}435{,}017$ and the inclusion–exclusion interval width is $1{,}114{,}113$. Their exact values satisfy $D>19\cdot8a^2W$ there. The induction, the fixed-width wheel argument for the smaller primes, and the exact residue coverage calculation are as proved in the earlier packets. [Interval choices and coloring](./README.md) · [Residue coverage and smaller-divisor condition](./FIFTEEN.md)

For the finite calculation every stratum with preceding product $D$ uses
$$
\left\lfloor\frac{14m}{D}\right\rfloor<t\le\left\lfloor\frac{19m}{D}\right\rfloor,\qquad a\nmid t,\qquad c=m+Dt.
$$
The arithmetic covers 1,652,642,321 pairs counted independently by the lengths of these congruence intervals after removing multiples of $a$. Of the 7,785 pairs retained after the initial screening, 322 use a single fresh color on $B$ and 6,154 use the affine plane with the sharper divisor test. Another 164 have exact probabilistic witnesses.

## The 164 probabilistic witnesses

Choose positive class sizes $a,b$ and parameters $r=c-1-ab\ge2$, $L=m-1-r$ and $\ell=\lceil L/a\rceil$, with $2\le\ell\le b$. Exclude every factorization $L=xy$ with $1\le x\le a$, $1\le y\le b$. Independently color each edge inside $B$ uniformly with one of $r$ fresh colors. For a fixed $\ell$-subset, the chance of missing one prescribed color is $(1-1/r)^{\binom\ell2}$. A union bound over colors and subsets proves that a coloring in which every $\ell$-subset contains every color exists whenever
$$
\binom b\ell r (r-1)^{\binom\ell2} < r^{\binom\ell2}.
$$
The full graph then uses all $c$ colors. If an infinite clique saw $m$ colors, its anchor counts would satisfy $xy\ge L$, hence $y\ge\ell$. All $r$ internal colors would appear, forcing the excluded equality $xy=L$. The program recomputes the binomial coefficient and both powers as exact integers. A floating-point prescreen merely avoids some fruitless comparisons. [Related probabilistic bipartition and prior work](../README.md) · [Ranđelović, *Exactly Colored Complete Subgraphs of Infinite Graphs*](https://arxiv.org/abs/2512.04233)

## The 1,145 explicit finite graphs

The remaining pairs have 1,140 ordinary homogeneous templates and five ordered templates. Each template describes finitely many anchor classes, their edges to the infinite tail, and one baseline color. A homogeneous role uses the baseline, one shared color, or separate colors for all its edges. For a tail role the private colors are indexed by anchors. An ordered role can also index its color by one endpoint. The templates are invariant under order-preserving relabeling of each selected anchor set, up to renaming colors. Thus checking every tuple of selected class sizes checks every infinite induced clique.

The literal verifiers allocate colors to the actual finite edges and tail attachments, check the full number of colors, and check that every prefix palette avoids its target. In the ordered mode they also recompute each palette independently from the class sizes. The replay assigned colors on 59,572,356 finite edges and checked 20,113,502 prefix palettes. The largest template has 599 anchors. Each row is consumed exactly once against the residual pair set. General homogeneous templates and their prior use here are credited to @ordinarybob. [Homogeneous verifier](../../bounded-nine-model.mjs) · [Ordered verifier](../../ordered-endpoints/ordered-endpoints.mjs) · [Explicit rows](./graphs-twenty.json)

Run `node twenty.mjs` and compare its JSON output to [verified-twenty.json](./verified-twenty.json). This packet supplies a mathematical proof and a computational certificate. The new band has no native Lean verification in this packet.
