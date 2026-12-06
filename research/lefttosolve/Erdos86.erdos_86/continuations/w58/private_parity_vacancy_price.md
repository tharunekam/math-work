# The sharp vacancy price for bounded private parity sketches

In direction $i$ let the edge indicator $f_i(x)$ depend on at most $r$ linear parity probes of the cube vertex. The probes and the Boolean readout may differ for every row. Write $p_i=\mathbb E f_i$, and let $v_{ij}$ denote the chance that the uniform $ij$ square has no edges. Assume that every square has at most three edges.

For each fixed $r$, the edge density $p$ and vacancy $v$ satisfy $2p+v\le1+o(1)$ in growing dimensions. In particular, density tending to one half forces vacancy tending to zero. Every point $2p+v=1$, $0\le p\le1/2$, is attainable with private rank at most one. Retain the triangular parity row (even number of ones on earlier coordinates) in the first $\lfloor qn\rfloor$ axes, with the other rows identically zero. Its edge and vacancy densities tend to $q/2$ and $1-q$, respectively.

The proof also allows arbitrary nonnegative directional weights $\pi_i$ of total one. Let $p_\pi=\sum_i\pi_i p_i$ and $v_\pi=\sum_{i\ne j}\pi_i\pi_jv_{ij}$, so a repeated independent draw contributes zero vacancy. For each $0<\eta<1$, put $D=\lfloor r(2^r-1)/\eta\rfloor$. There is a finite constant $C_r$, independent of dimension, for which
$$
2p_\pi+v_\pi\le1+\eta+(1+2^{D+1}C_r)\max_i\pi_i.                \tag{1}
$$
Thus the same limiting price holds whenever the largest individual weight tends to zero. For equal weights, $v_\pi=(1-1/n)v$, so one additional $1/n$ bounds the usual normalization. All averages below are finite.

## Two finite linear facts

Work on the full cube as a vector space over $\mathbb F_2$. Let $V_i$ be the span of characters with nonzero Fourier coefficient in $f_i$. Then $\dim V_i\le r$, $f_i$ depends only on their values, and every character in $V_i$ vanishes on $e_i$, because $f_i(x+e_i)=f_i(x)$. If rank was defined on a fixed parity shore, pull its probes back along the linear map sending a vertex to the even endpoint of its direction-$i$ edge. The same dimension bound follows.

One may take $C_0=1/2$ and $C_r=1/2+(2^r-1)C_{r-1}$ for $r\ge1$, bounding $\sum_i(p_i-1/2)_+$. Indeed two rows of mean above one half have positive probabilities of occupying both opposite edges in their mutual square, by the union bound. Their occupied-pair flags cannot occur together. If $V_i\cap V_j=0$, those flags would be independent. Fix a high row $i$, and assign each other high row $j$ to one nonzero common character $\chi\in V_i\cap V_j$. For a group so obtained, $\chi(e_j)=0$ for every member. Freeze the axes outside the group. Each group row loses at least one parity probe on every resulting face. Averaging the induction hypothesis over those faces bounds the group's total unconditioned surplus by $C_{r-1}$. At rank zero at most one row can be identically one. This proves the claim, including when there are no high rows.

There exists a subspace $W$ of the character space of dimension $d\le D$ such that the quotient images of $V_i,V_j$ meet trivially except on ordered distinct pairs of total weight at most $\eta$. To construct it, begin at zero. In the quotient by the current space give each nonzero character $h$ mass $m_h=\sum_{i:h\in\overline V_i}\pi_i$. Their masses sum to at most $2^r-1$. If the weight of offending pairs is greater than $\eta$, the union bound gives $\sum_h m_h^2>\eta$. Thus some $m_h>\eta/(2^r-1)$. Adjoin any lift of $h$. The mean remaining dimension $\sum_i\pi_i\dim\overline V_i$ falls by $m_h$ and began at most $r$. At rank zero one may use $W=0$.

## Conditional directional means

Write $\lambda=x|_W\in W^*$ for the values of $W$ on a random vertex, $h_i=e_i|_W$, and $p_i(\lambda)=\mathbb E[f_i\mid\lambda]$. For every $\lambda$,
$$
\sum_i (p_i(\lambda)-1/2)_+\le2^d C_r.                             \tag{2}
$$
Partition the axes by $h_i$. In one class select the subset $J$ with positive conditional surplus. Within each coordinate $J$-face the $W$-fiber, when nonempty, is the whole face if the common label is zero and a parity shore of the face otherwise. A direction-$i$ row, $i\in J$, has the same mean on either shore as on the full face, by flipping its own input bit. Therefore the conditional sum of the row means is an average of genuine face sums. All restrictions have private rank at most $r$ and are square-free. On each such face the signed surplus over the selected axes is at most $C_r$. Sum over the at most $2^d$ classes. The argument works even for a single selected axis.

## Conditioning a square

For a good pair $i\ne j$, condition on $\lambda$. The two indicator vectors
$$
(f_i(x), f_i(x+e_j)),\qquad (f_j(x), f_j(x+e_i))
$$
are independent. Indeed each is determined by the restriction of $x$ to its own $V_i$ or $V_j$, and the quotient images are disjoint subspaces. Conditional on $W$, the two remaining systems of linear coordinates are independent uniform bits. Put $m_i=p_i(\lambda)+p_i(\lambda+h_j)$ and $m_j=p_j(\lambda)+p_j(\lambda+h_i)$, the expected sums of the two flags in the respective vectors.

Since a full square is forbidden, at least one of the independent pairs never has two ones. Suppose this is $i$. Then $m_i\le1$ and the probability that its two edges are absent is exactly $1-m_i$. For row $j$ that probability is at most $1-m_j/2$. Consequently
$$
\frac{m_i+m_j}{2}+v_{ij}(\lambda)-1
\le\frac{m_i(m_j-1)}2
\le\frac{(m_i-1)_++(m_j-1)_+}2.                                    \tag{3}
$$
The interchanged case gives the same final bound. Under uniform $\lambda$, each summand satisfies $\mathbb E(m_i-1)_+\le2\mathbb E(p_i(\lambda)-1/2)_+$ by translation on $W^*$. Summing (3) with weights $\pi_i\pi_j$ over good pairs costs at most $2\max_i\pi_i\,2^d C_r$ by (2). On any bad pair the unconditional excess costs at most one because $v_{ij}\le1-\max(p_i,p_j)$. On the diagonal the excess $2p_i-1$ costs at most one. Its total weight is at most $\max_i\pi_i$. These three estimates prove (1).

## A linear finite error at private rank two

At rank at most two a nonconstant row of mean one half is an affine halfspace. A row of mean one quarter is the indicator of an affine flat of codimension two. For two rows whose means are at most one half, consider their contribution $e_{ij}=p_i+p_j+v_{ij}-1$.

If one row is zero, $e_{ij}\le0$. Two halfspace rows have $v_{ij}=0$: if either changes under the other axis its opposite pair is always occupied somewhere, and otherwise square-freeness makes their two halfspaces disjoint and therefore complementary. For two quarter rows, if either changes under the other axis its two translates are disjoint, leaving at most one half of the roots empty. If both are invariant, their supports are disjoint, again leaving one half. Thus $e_{ij}\le0$ in either case.

For a halfspace $i$ and a quarter-flat $j$, vacancy vanishes if the halfspace changes across $j$. If the quarter-flat is also invariant under the other direction and the halfspace is invariant, disjointness gives $v_{ij}=1/4$. In the remaining case the union of the quarter-flat and its translate along $i$ is an affine halfspace defined by a nonzero character in $V_j$. Both rows are absent with probability $1/4$ unless this character coincides with the character of $i$. A positive excess then requires that row $i$ be exactly the indicator of that union, giving excess $1/4$. For fixed $j$ there are only three candidate halfspaces: for each nonzero character in $V_j$ only one of its halves contains the original quarter-flat. At most one row can be the indicator of any given such halfspace, since two identical nonempty rows are independent of both their own axes and would form a full square. Thus these exceptions contribute at most $3n/4$ in the unordered sum of excesses.

At most $4C_2$ rows can have mean above one half by granularity and the finite bound above. Every pair touching them costs at most one. Hence for $n\ge2$,
$$
2p+v\le1+\frac{8C_2}{n}+\frac{3}{2(n-1)}.
$$
The sharper known positive-surplus bound $C_2=1$ may be used in this inequality. The general finite constant proved above also suffices.

## Perturbations

For uniform directional sampling, the result also applies to square-free graphs at vanishing mean Hamming distance from fixed-rank private parity rows. Rank is preserved by face restriction. On a uniform $b$-face the expected density and vacancy equal their ambient values. If the approximant has full-square density $f$, the fraction of $b$-faces containing any full square is at most $\binom b2 2^{b-2}f$. Apply the finite rank bound on every other face and use the trivial bound $2p+v\le3$ on the exceptional ones. When an actual square-free graph differs from the approximant on a fraction $\delta$ of edges, $f\le4\delta$ and the difference of their values $2p+v$ is at most $6\delta$. Taking first the ambient limit and then $b\to\infty$ proves the claim.

These arguments establish vacancy control inside the bounded private-rank class. Obtaining a near-extremizer with bounded or effectively small private rank from an unrestricted sequence remains open.

Run `node private_parity_vacancy_price.js` and compare stdout with `private_parity_vacancy_price.json`. The replay exhausts all square-free two- and three-cubes, every character subspace and every coset, testing conditional factorization, the price inequality and weighted character-space enlargement.
