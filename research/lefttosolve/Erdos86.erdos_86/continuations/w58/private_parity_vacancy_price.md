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

## An unrestricted approximation and entropy obstruction

The finite high-bias result in `row_translation_entropy.md` states that in any square-free graph fewer than
$$
M(\gamma,r)=(1+4/\gamma^2)(16/\gamma^2)^r2^{r(r+1)/2}
$$
rows can simultaneously have signed bias at least $\gamma$ and error at most $\gamma^2/32$ from a private rank-$r$ approximation, for $0<\gamma<1$. This permits a uniform error modulus for the vacancy price. Fix any square-free graph, choose one invariant edge-row approximant of private rank at most $r$ per direction, and let $\delta$ be their mean error with weights $\pi$. With $D$ as in (1),
$$
2p_\pi+v_\pi\le 1+\eta+\gamma+
       (1+2^D M(\gamma,r))\max_i\pi_i+
       (8+32/\gamma^2)\delta+2\sqrt\delta .                         \tag{4}
$$
The full graph need not have bounded private rank.

Build $W$ from the approximants. Write $p_i(\lambda)$ and $e_i(\lambda)$ for the conditional means and prediction errors of the actual rows. For each class of directions with a common $h_i$, select the axes of positive conditional surplus. To include varying weights, also require $\pi_i\ge a$ and integrate in $a$ from zero to $\max\pi_i$. On every coordinate face in this selected set $J$, the true graph is square-free, and the approximants still have rank at most $r$. The sum of positive row surpluses is at most
$$
\gamma |J|/2+M(\gamma,r)/2+(16/\gamma^2)\sum_{i\in J} e_i(\text{face}).
$$
Indeed low-bias rows cost at most $\gamma/2$ each, the high-bias rows with small error number fewer than $M$, and any other high row costs at most $1/2$ and has error greater than $\gamma^2/32$. The signed face sum over the selected axes is bounded by this positive sum. On the $W$-fiber, error and edge means on a parity shore agree with the full face because both indicators ignore their own bit. The selected axes all have positive conditional surplus, so averaging the signed face inequality, integrating the weights, and summing the classes gives
$$
\sum_i\pi_i(p_i(\lambda)-1/2)_+
\le\gamma/2+2^d M(\gamma,r)\max\pi_i/2+
       (16/\gamma^2)\sum_i\pi_i e_i(\lambda).
$$
For the approximants' conditional means add at most the last weighted error sum with coefficient one.

For a good pair of approximants, write $O_i,O_j$ for their conditional probabilities of two retained opposite edges. Conditional independence makes the full-square probability $O_iO_j$. Choose $i$ with smaller $O_i$ and write $m_i,m_j$ for the two conditional mean sums. Its own zero-pair probability equals $1-m_i+O_i$, and $m_i\le1+O_i$. The price excess for the approximants is therefore at most
$$
\frac{m_i(m_j-1)}2+O_i(1-m_j/2)
\le \tfrac12(m_j-1)_++O_i.
$$
For the last inequality, if $m_j\ge1$ use $m_i\le1+O_i$; if $m_j<1$ discard the nonpositive first term. In either case (3) holds with the extra term $\sqrt{O_iO_j}$. Over good pairs and all $\lambda$, its total is at most the square root of the full-square density of the approximants under the weighted distinct-pair draws (diagonal counted as zero). This density is at most $4\delta$ by comparison with the actual square-free graph. Replacing the approximants' value of $2p_\pi+v_\pi$ with the true value costs at most $6\delta$. The bad-pair and diagonal bounds used for (1) apply to arbitrary approximants. Combining the estimates proves (4).

In particular suppose $\max\pi_i\to0$ and $2p_\pi+v_\pi\ge1+\varepsilon$ for a fixed $0<\varepsilon<1$. For every $c<1$ with $c>0$, eventually the mean approximation error is greater than $\varepsilon^3/8192$ for every private sketch rank
$$
r\le c\log_2\log_2(1/\max\pi_i).
$$
Use $\eta=\gamma=\varepsilon/6$ in (4). In this range $D=o(\log(1/\max\pi_i))$ and $\log_2 M=O_\varepsilon(r^2+1)$. The additive terms of (4) at the stated error are strictly less than $\varepsilon$ for all sufficiently small maximum atoms.

For the signed row $X_i=2f_i-1$ let $H_i$ be the Shannon entropy in bits of its squared Walsh coefficients. The span of the $r$ largest Fourier atoms admits a Boolean predictor with error at most half the Walsh mass outside that span: condition on the span and use $1-|u|\le1-u^2$ for the conditional mean $u$. Every remaining atom has mass at most $1/r$, so this error is at most $H_i/(2\log_2 r)$ for $r\ge2$. Thus the price gap forces
$$
\sum_i\pi_i H_i=\Omega_\varepsilon\!\left(\log\log\log(1/\max_i\pi_i)\right).
$$
This also applies at edge density tending to one half if a positive fraction of the weighted squares stay empty.

## Finding a common character on a dense set of expensive pairs

The rank range in the last obstruction can be improved to $c(\log_2(1/\max\pi_i))^{1/3}$ for every fixed $0<c<\sqrt[3]{3}$. Consequently a fixed positive gap $2p_\pi+v_\pi\ge1+\varepsilon$ forces mean individual-row Fourier entropy $\Omega_\varepsilon(\log\log(1/\max\pi_i))$. The argument below uses restrictions of the original square-free graph, including when its private-rank approximants themselves have full squares.

Fix $0<\varepsilon<1$, $\pi_*=\max_i\pi_i\le\varepsilon/8$, and put
$$
\gamma=\varepsilon/32,\quad \tau=\varepsilon^3/2^{24},\quad
K=16M(\gamma,r)/\varepsilon,\quad q_0=\varepsilon/4.
$$
Suppose contrary to the claimed obstruction that the mean prediction error $\delta\le\varepsilon\tau/16$. Remove the rows whose individual errors exceed $\tau$, leaving a set $U$ of mass at least $1/2$. Declare an ordered distinct pair expensive when its actual unconditional excess $p_i+p_j+v_{ij}-1$ is at least $\varepsilon/2$. Before deleting rows, expensive pairs have total mass at least $\varepsilon/2-\pi_*$, since no pair contributes excess above one and the diagonal costs at most $\pi_*$. The deletion costs at most $2\delta/\tau$ in pair mass. Thus expensive pairs have density at least $q_0$ in $U\times U$ under the normalized row weights.

At each stage all approximant spaces in $U$ contain a common space $W$ of dimension $k$, initially zero. Write $A_i(W)=\mathbb E_\lambda(p_i(\lambda)-1/2)_+$ for the actual rows. At most $K$ members of $U$ have $A_i(W)>\varepsilon/16$. Indeed $W$ annihilates the coordinate axes of all these rows. The restriction argument for (4), applied to *any* subset $J\subseteq U$ and selecting the rows of positive bias separately on each $\lambda$, gives
$$
\sum_{i\in J}A_i(W)\le |J|\gamma/2+ M(\gamma,r)/2+
(16/\gamma^2)\sum_{i\in J}e_i,
$$
where $e_i\le\tau$ is the full-cube prediction error. Taking the exceptional subset proves the count because $\gamma/2+16\tau/\gamma^2<\varepsilon/32$. There is only one axis label on $W$ in this argument.

If $i,j$ are both nonexceptional and their residual spaces modulo $W$ are disjoint, the actual pair cannot be expensive. The conditional independent-pair estimate used in (4), now for just these two approximants, bounds the actual pair excess by
$$
A_i(W)+A_j(W)+4(e_i+e_j)+\sqrt{2(e_i+e_j)}
\le\varepsilon/8+8\tau+2\sqrt\tau<\varepsilon/2.
$$
Here the approximation changes the two means and the vacancy by at most $3(e_i+e_j)$ together. Replacing the conditional means in the positive parts costs at most $e_i+e_j$, and the approximant full-square probability is at most $2(e_i+e_j)$.

Suppose the current $U$ has mass $S$ and expensive-pair density at least $q$, with $Sq\ge8K\pi_*$. Pairs touching an exceptional row have conditional mass at most $2K\pi_*/S\le q/4$. Consequently expensive pairs with a nonzero shared residual character have conditional mass at least $3q/4$. For any nonzero residual character $h$, let $U_h$ be the rows whose residual spaces contain it and $a_h$ their mass divided by $S$. At stage $k<r$, let $B_k=2^{r-k}-1$, so $\sum_h a_h\le B_k$. The squares $U_h\times U_h$ with $a_h<q/(8B_k)$ have total conditional mass at most $q/8$, summing even with multiplicity. If every remaining square had expensive-pair density less than $q/(4B_k)$, their combined contribution counting multiplicity would be at most $(q/(4B_k))\sum_h a_h^2\le q/4$. This cannot cover the remaining expensive mass. Thus we may pass to a common-character square of relative side mass at least $q/(8B_k)$ and expensive-pair density at least $q/(4B_k)$. A lift of $h$ lies in every retained $V_i$, because these spaces already contain $W$; extend $W$ by that lift.

After $r$ steps there are no nonzero residual spaces, contradicting the positive expensive mass off the exceptional rows. All intermediate size conditions, including the terminal one, hold if
$$
\frac1{\pi_*}\ \ge\ \frac{16K}{q_0}
   \prod_{k=0}^{r-1}\frac{8B_k}{q_0}(4B_k)^{r-k}.                 \tag{5}
$$
Indeed start at $S\ge1/2$, iterating the two displayed side-mass and density factors; the resulting lower bound for $Sq$ decreases with each step. This proves that (5) forces $\delta>\varepsilon^4/2^{28}$ whenever the asserted price gap holds. The base-two logarithm of the right side is at most $r^3/3+O_\varepsilon(r^2+1)$, using $\log_2 B_k\le r-k$ and the formula for $M$. This gives the claimed cube-root range and, by the same largest-Fourier-atoms predictor, the double-logarithmic entropy lower bound. This condition applies even at limiting edge density exactly one half, where a positive vacancy alone suffices.

These arguments establish vacancy control inside the bounded private-rank class. Obtaining a near-extremizer with bounded or effectively small private rank from an unrestricted sequence remains open.

Run `node private_parity_vacancy_price.js` and compare stdout with `private_parity_vacancy_price.json`. The replay exhausts all square-free two- and three-cubes, every character subspace and every coset, testing conditional factorization, the price inequality and weighted character-space enlargement.
