# The sharp vacancy price for bounded private parity sketches

In direction $i$ let the edge indicator $f_i(x)$ depend on at most $r$ linear parity probes of the cube vertex. The probes and the Boolean readout may differ for every row. Write $p_i=\mathbb E f_i$, and let $v_{ij}$ denote the chance that the uniform $ij$ square has no edges. Assume that every square has at most three edges.

For each fixed $r$, the edge density $p$ and vacancy $v$ satisfy $2p+v\le1+O_r(1/n)$ in growing dimensions. In particular, density tending to one half forces vacancy tending to zero. Every point $2p+v=1$, $0\le p\le1/2$, is attainable with private rank at most one. Retain the triangular parity row (even number of ones on earlier coordinates) in the first $\lfloor qn\rfloor$ axes, with the other rows identically zero. Its edge and vacancy densities tend to $q/2$ and $1-q$, respectively.

For arbitrary nonnegative direction weights $\pi_i$ summing to one, write $\pi_*=\max_i\pi_i$, $p_\pi=\sum_i\pi_i p_i$ and $v_\pi=\sum_{i\ne j}\pi_i\pi_jv_{ij}$. Thus a repeated independent draw contributes zero vacancy. For equal weights $v_\pi=(1-1/n)v$. Let $G(r,d)$ denote the number of $d$-dimensional subspaces of an $r$-dimensional binary vector space. There are finite constants $C_s$ for which
$$
2p_\pi+v_\pi\le1+\left(1+2\sum_{d=0}^{r} G(r,d) C_{r-d}\right)\pi_*. \tag{1}
$$
Every fixed-rank sequence therefore obeys the sharp limiting price if the individual weights are diffuse. The unrestricted approximation bound below also gives a mean Fourier entropy lower bound of order $\log\log(1/\pi_*)$ for a fixed gap above this price.

## A finite bound on positive directional surplus

Work on the full cube as a vector space over $\mathbb F_2$. Let $V_i$ be the span of characters with nonzero Fourier coefficient in $f_i$. Then $\dim V_i\le r$, $f_i$ depends only on their values, and every character in $V_i$ vanishes on $e_i$, because $f_i(x+e_i)=f_i(x)$. If rank was defined on a fixed parity shore, pull its probes back along the linear map sending a vertex to the even endpoint of its direction-$i$ edge. The same dimension bound follows.

One may take $C_0=1/2$ and $C_r=1/2+(2^r-1)C_{r-1}$ for $r\ge1$, bounding $\sum_i(p_i-1/2)_+$. Indeed two rows of mean above one half have positive probabilities of occupying both opposite edges in their mutual square, by the union bound. Their occupied-pair flags cannot occur together. If $V_i\cap V_j=0$, those flags would be independent. Fix a high row $i$, and assign each other high row $j$ to one nonzero common character $\chi\in V_i\cap V_j$. For a group so obtained, $\chi(e_j)=0$ for every member. Freeze the axes outside the group. Each group row loses at least one parity probe on every resulting face. Averaging the induction hypothesis over those faces bounds the group's total unconditioned surplus by $C_{r-1}$. At rank zero at most one row can be identically one. This proves the claim, including when there are no high rows.

## Conditioning on the pair's own common information

For a character space $W$ write $\lambda=x|_W\in W^*$, $p_i(\lambda)=\mathbb E[f_i\mid\lambda]$ and $A_i(W)=\mathbb E_\lambda(p_i(\lambda)-1/2)_+$. For $U_W=\{i:W\subseteq V_i\}$ and $d=\dim W\le r$,
$$
\sum_{i\in U_W} A_i(W)\le C_{r-d}.                                  \tag{2}
$$
Indeed for each $\lambda$ take the subset $J$ of $U_W$ with positive conditional surplus. Every selected axis annihilates $W$, so the fiber over $\lambda$ is a disjoint union of whole $J$-coordinate faces. On each such face every selected row has rank at most $r-d$, and the graph remains square-free. Its signed sum over $J$ is bounded by $C_{r-d}$. Average over the faces and then over $\lambda$. The selected subset can depend on $\lambda$.

For fixed $i\ne j$ take $W=V_i\cap V_j$. Given $\lambda$, the two vectors
$$
(f_i(x),f_i(x+e_j)),\qquad(f_j(x),f_j(x+e_i))
$$
are independent, because the residual spaces of linear observations $V_i/W,V_j/W$ intersect trivially. Since $W$ annihilates both axes, the sums of their conditional means are $m_i=2p_i(\lambda)$ and $m_j=2p_j(\lambda)$. Square-freeness forces at least one of the two independent vectors to have zero probability of double occupancy. Suppose it is $i$. Its zero-pair probability is then $1-m_i$, while that for $j$ is at most $1-m_j/2$. Thus
$$
(m_i+m_j)/2+v_{ij}(\lambda)-1\le m_i(m_j-1)/2
\le ((m_i-1)_++(m_j-1)_+)/2 .
$$
After averaging, the excess $p_i+p_j+v_{ij}-1$ is at most $A_i(W)+A_j(W)$.

Fix $j$ and group the possible $i$ according to their intersection $W\subseteq V_j$. For a given $W$ the sum of $\pi_i A_i(W)$ costs at most $\pi_* C_{r-d}$ by (2). There are at most $G(r,d)$ choices of dimension $d$. Sum in $j$ and include the symmetric term. The diagonal excess $2p_i-1$ costs at most one. This proves (1).

## A linear finite error at private rank two

At rank at most two a nonconstant row of mean one half is an affine halfspace. A row of mean one quarter is the indicator of an affine flat of codimension two. For two rows whose means are at most one half, consider their contribution $e_{ij}=p_i+p_j+v_{ij}-1$.

If one row is zero, $e_{ij}\le0$. Two halfspace rows have $v_{ij}=0$: if either changes under the other axis its opposite pair is always occupied somewhere, and otherwise square-freeness makes their two halfspaces disjoint and therefore complementary. For two quarter rows, if either changes under the other axis its two translates are disjoint, leaving at most one half of the roots empty. If both are invariant, their supports are disjoint, again leaving one half. Thus $e_{ij}\le0$ in either case.

For a halfspace $i$ and a quarter-flat $j$, vacancy vanishes if the halfspace changes across $j$. If the quarter-flat is also invariant under the other direction and the halfspace is invariant, disjointness gives $v_{ij}=1/4$. In the remaining case the union of the quarter-flat and its translate along $i$ is an affine halfspace defined by a nonzero character in $V_j$. Both rows are absent with probability $1/4$ unless this character coincides with the character of $i$. A positive excess then requires that row $i$ be exactly the indicator of that union, giving excess $1/4$. For fixed $j$ there are only three candidate halfspaces: for each nonzero character in $V_j$ only one of its halves contains the original quarter-flat. At most one row can be the indicator of any given such halfspace, since two identical nonempty rows are independent of both their own axes and would form a full square. Thus these exceptions contribute at most $3n/4$ in the unordered sum of excesses.

At most $4C_2$ rows can have mean above one half by granularity and the finite bound above. Every pair touching them costs at most one. Hence for $n\ge2$,
$$
2p+v\le1+\frac{8C_2}{n}+\frac{3}{2(n-1)}.
$$
The sharper known positive-surplus bound $C_2=1$ may be used in this inequality. The general finite constant proved above also suffices.

## Unrestricted graphs approximated by private parity rows

Fix any square-free graph and a private rank-$r$ approximant $f_i'$ of each row that ignores its own input bit. Let $e_i$ be its Hamming error and $\delta=\sum_i\pi_i e_i$. For $0<\gamma<1$, the [row-translation entropy theorem](row_translation_entropy.md) bounds by
$$
M(\gamma,s)=(1+4/\gamma^2)(16/\gamma^2)^s2^{s(s+1)/2}
$$
the number of rows of a square-free graph that simultaneously have signed bias at least $\gamma$ and error at most $\gamma^2/32$ from private rank-$s$ predictors. With the same notation the finite price bound is
$$
2p_\pi+v_\pi\le 1+\gamma+
\left(1+\sum_{d=0}^rG(r,d)M(\gamma,r-d)\right)\pi_*
+(8+32/\gamma^2)\delta+2\sqrt\delta .                                \tag{3}
$$

Use spaces $V_i$ from the approximants and the actual rows to define $p_i(\lambda)$ and $A_i(W)$. For fixed $W$ and any $L\subseteq U_W$, select the positive conditional surplus axes inside $L$ on each fiber. As in (2), decompose into genuine faces. The approximants on them have rank at most $r-d$. On a face over the selected axes $J$, the sum of positive actual surpluses is at most
$$
|J|\gamma/2+M(\gamma,r-d)/2+(16/\gamma^2)\sum_{i\in J}e_i(\text{face}).
$$
Low-bias rows cost at most $\gamma/2$ each. Fewer than $M$ high-bias rows have small error, and every other high row costs at most $1/2$ and has error greater than $\gamma^2/32$. On each face the signed sum over the selected axes is bounded by this positive sum. In averaging over $\lambda$, enlarge the error sum from the selected axes to all of $L$. Hence
$$
\sum_{i\in L}A_i(W)\le |L|\gamma/2+M(\gamma,r-d)/2+
(16/\gamma^2)\sum_{i\in L}e_i.
$$
Take $L$ to be the indices exceeding their individual baseline $b_i=\gamma/2+16e_i/\gamma^2$. This yields
$$
\sum_{i\in U_W}(A_i(W)-b_i)_+\le M(\gamma,r-d)/2.                  \tag{4}
$$

For an individual pair use $W=V_i\cap V_j$. Its two approximant vectors are conditionally independent. Write $O_i,O_j$ for their conditional double-one probabilities and $m_i,m_j$ for their mean sums, interchanging the rows to make $O_i$ smaller. The first zero-pair probability is $1-m_i+O_i$, with $m_i\le1+O_i$. The second is at most $1-m_j/2$. Consequently the approximant price excess conditionally is at most
$$
m_i(m_j-1)/2+O_i(1-m_j/2)\le(m_j-1)_+/2+O_i.
$$
For $m_j\ge1$ use $m_i\le1+O_i$; otherwise discard the nonpositive first term. Also $O_i\le\sqrt{O_iO_j}$ and $O_iO_j$ is the conditional full-square probability. Its unconditional average is at most $2(e_i+e_j)$ by square-freeness of the true graph. After averaging, the sum of the two approximant positive parts $(m_i-1)_+/2$, $(m_j-1)_+/2$ costs at most $A_i(W)+A_j(W)+e_i+e_j$. Replacing the approximants' two densities and vacancy by the actual ones costs at most $3(e_i+e_j)$. This proves
$$
p_i+p_j+v_{ij}-1\le A_i(W)+A_j(W)+4(e_i+e_j)+\sqrt{2(e_i+e_j)}.
$$
Clip each $A_i(W)$ at its baseline $b_i$. Apply (4) to its remainder once per possible subspace of the other row, as for (1). The baselines cost at most $\gamma+32\delta/\gamma^2$, the explicit linear error costs at most $8\delta$, and the square root averages to at most $2\sqrt\delta$. This proves (3).

## Fourier entropy at positive vacancy price

Suppose $\pi_*\to0$ and $2p_\pi+v_\pi\ge1+\varepsilon$ for fixed $0<\varepsilon<1$. For every fixed $0<c<\sqrt2$, eventually all private parity sketches of rank
$$
r\le c\sqrt{\log_2(1/\pi_*)}
$$
have mean Hamming error greater than $\varepsilon^3/8192$.

Indeed $G(r,d)\le4\,2^{d(r-d)}$, by the Gaussian binomial product and $\prod_{k\ge1}(1-2^{-k})\ge1/4$. For the last estimate keep the first two factors and bound the remaining product below by one minus the sum of the remaining deficits. Set $s=r-d$. The leading exponent of $G(r,d)M(\gamma,s)$ is $ds+s^2/2=(r^2-d^2)/2$. Thus the base-two logarithm of the sum in (3) is at most $r^2/2+O_\gamma(r+\log(r+1)+1)$. Choose $\gamma=\varepsilon/4$. The maximum-atom term tends to zero in the stated range, while the remaining terms at $\delta\le\varepsilon^3/8192$ sum to strictly less than $\varepsilon$ above one.

For the signed row $X_i=2f_i-1$ let $H_i$ be the Shannon entropy in bits of its squared Walsh coefficients. Their $r$ largest atoms span a private sketch with error at most half the Walsh mass outside that span: condition on the span and use $1-|u|\le1-u^2$ for the conditional mean $u$. Every remaining atom has mass at most $1/r$, so this error is at most $H_i/(2\log_2 r)$ for $r\ge2$. Therefore
$$
\sum_i\pi_i H_i=\Omega_\varepsilon\big(\log\log(1/\pi_*)\big).
$$
This includes edge density tending to one half with a positive vacancy. Equation (3) also gives the sharp limiting price for graphs admitting arbitrarily accurate approximations in mean at a dimension-independent rank for each prescribed tolerance: take first the dimension limit, then send the error to zero and finally $\gamma$ to zero. Existence of a near-extremizer of this kind is open in the unrestricted problem.

Run `node private_parity_vacancy_price.js` and compare stdout with `private_parity_vacancy_price.json`. The replay exhausts all square-free two- and three-cubes, every character subspace and its cosets. It checks conditional factorizations and price inequalities, including perturbed two-pair laws.
