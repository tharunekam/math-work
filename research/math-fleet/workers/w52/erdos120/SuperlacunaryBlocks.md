# Almost-full avoiding witnesses for a class of superlacunary sequences

Let $q_j\in(0,1)$ be any prescribed sequence tending to zero, and let
$u_n>0$ be any prescribed termwise upper bounds. There exists a strictly
decreasing positive sequence $a_n\le u_n$ whose consecutive ratios tend
to zero, with these two further properties.

* Each finite block is geometric with common ratio $q_j$, and the ratio
  at the junction after block $j$ is at most $q_j$.
* For every $\eta>0$ there is a compact $K\subset[0,1]$ of measure
  $>1-\eta$ avoiding every translate and every nonzero real dilation of
  $\{a_n:n\ge1\}$.

This is an existence result for a subclass of the remaining hypothesis of
Erdős 120. The construction chooses the block lengths and the scaling
factors. It gives no assertion for every previously fixed superlacunary
sequence. It uses only the already proved case of a single fixed geometric
ratio at a time, finite compactness, and periodicity.

## A robust finite block

For $q\in(0,1)$, $0<\varepsilon<1$ and an integer $j\ge1$, there are a
closed one-periodic set $P$ with $|[0,1]\setminus P|<\varepsilon$, an
integer $L\ge1$, and a tolerance $\rho>0$ with the following property.
For any real $z_1,\dots,z_L$ with $|z_n-q^n|<\rho$, every $b\in\mathbb R$
and every $s$ with $1/j\le |s|\le j$, one of the points $b+s z_n$ is outside
$P$.

By geometric avoidance choose a compact set in $[0,1]$ of measure
$>1-\varepsilon/2$ avoiding every nonzero affine image of the full
geometric sequence. Intersect it with $[\varepsilon/8,1-\varepsilon/8]$,
preserving measure $>1-\varepsilon$. Write $K_0$ for this smaller compact
set and $P=\bigcup_{m\in\mathbb Z}(K_0+m)$. These translates are closed,
locally finite and separated by a positive gap. If $b+s q^n\in P$ for
all $n$, compactness locally gives $b\in P$. Separation then forces
all sufficiently late terms into a **single** translate $K_0+m$. The
geometric tail is a nonzero dilation of the original sequence, contrary
to the choice of $K_0$. This applies to either sign of $s$.
[Geometric case, OpenAI (2026)](https://github.com/openai/math/tree/main/preprints/The-geometric-case-of-the-Erdos-similarity-conjecture-October-5-2026)

It suffices by periodicity to take $b\in[0,1]$. On the compact parameter
set $[0,1]\times([-j,-1/j]\cup[1/j,j])$ each pair $(b,s)$ belongs to some
open set on which $b+s q^n\notin P$. A finite subcover gives a prefix
length $L$. The continuous function
$\max_{1\le n\le L}\operatorname{dist}(b+s q^n,P)$ now has a strictly
positive minimum $d$ there. Take $\rho=d/(2j)$. The distance function is
one-Lipschitz, so every such perturbed block has the asserted property.

## Concatenation with exact measure accounting

Apply the block lemma separately to $(q_j,2^{-j-2},j)$ to obtain
$P_j,L_j,\rho_j$. Choose block $j$ to consist of
$\delta_jq_j,\ldots,\delta_jq_j^{L_j}$, where $\delta_j=1/m_j$ for a positive
integer $m_j$. After $L_j$ is known, only finitely many termwise inequalities
$a_n\le u_n$ must hold in that block. Take $m_j$ large enough for all of
them, for $\delta_j<2^{-j}$, and at every junction ensure
$\delta_{j+1}q_{j+1}\le q_j\delta_jq_j^{L_j}$. This yields a strictly
decreasing positive null sequence. Every adjacent ratio within block $j$
equals $q_j$, and the following junction ratio is at most $q_j$. As every
block is finite, the consecutive ratios of the full enumeration tend to zero.

For each $J\ge1$ set
$$
K_J=[0,1]\cap\bigcap_{j\ge J}\delta_j P_j .
$$
These sets are compact. Since $1/\delta_j$ is an integer, the interval $[0,1]$
contains an exact integer number of periods of $\delta_j P_j$. Its removed
measure is exactly $|[0,1]\setminus P_j|<2^{-j-2}$. Hence
$|K_J|\ge1-\sum_{j\ge J}2^{-j-2}$. Given a putative copy $b+sA\subset K_J$,
choose $j\ge J$ sufficiently large that $1/j\le|s|\le j$. The $j$th
block would imply $b/\delta_j+s q_j^n\in P_j$ for every $1\le n\le L_j$,
contrary to finite blocking. Take $J$ large for any prescribed $\eta$.

## Stability and scope

The identical witness argument works for any set containing sufficiently
accurate normalized copies of all sufficiently late chosen finite blocks.
More precisely, if a set contains $v_j+\delta_j z_{j,n}$ for
$1\le n\le L_j$ with $|z_{j,n}-q_j^n|<\rho_j$, then for each slope $s$ the
free translation in the block lemma absorbs $(b+s v_j)/\delta_j$. It also
suffices to contain these blocks for an unbounded set of $j$. The compact
witness is still $K_J$.

Neither arbitrary termwise smallness nor the limit of consecutive ratios
ensures these finite patterns occur in a given sequence. The construction
therefore identifies a sufficient finite-configuration condition without
resolving the universal target.
