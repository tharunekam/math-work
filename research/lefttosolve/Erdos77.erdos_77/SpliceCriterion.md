# Two-block splice: a finite census test and its limits

This is a mathematical review, not a Lean verification or a claim to resolve
Erdős 77. It uses only the defining finite Ramsey threshold and counting.

## The inequality and its strict converse test

Fix `k ≥ 2`. Let `G,H` be two-color `K_k`-avoiders on **disjoint copies**
of vertex sets of sizes `g,h`. Keep all within-block colors and color each
cross-edge independently red with probability `p∈[0,1]`. Write `r_i(J)` and
`b_i(J)` for the numbers of red and blue `i`-cliques; in particular,
`r_1(J)=b_1(J)=|J|`. If `g+h ≥ R(k)`, then

\[
1\le Z_p(G,H):=\sum_{i=1}^{k-1}
\bigl[r_i(G)r_j(H)p^{ij}+b_i(G)b_j(H)(1-p)^{ij}\bigr],\qquad j=k-i.
\tag{1}
\]

Every monochromatic `K_k` must cross the interface. A particular pair of
internal cliques of sizes `i,j` extends to a clique of its color exactly when
all `ij` distinct cross-edges have that color. Thus `Z_p` is the **exact
expectation** of the number of crossing monochromatic `K_k` vertex sets.
No independence between different candidate witnesses is used. Every outcome
has a witness at or above the Ramsey threshold, proving (1), including at
equality `g+h=R(k)`. Conversely, `Z_p<1` gives a positive-probability
avoiding interface and hence `R(k)>g+h`. `Z_p≥1` alone proves no
unavoidability. If `Z_p=1` *and* every supported coloring has a witness,
then every supported coloring has exactly one.

All exponents `ij` are positive. At `p=1` the interface is an all-red join:
an avoider exists precisely if the largest red clique sizes in `G,H` sum
to less than `k` (the blue within-block sizes already are below `k`). The
`p=0` statement exchanges colors. For `k=2` the only feasible threshold
example consists of two singletons and (1) reads `1≤p+(1-p)=1`.

Complementing `H` gives a second valid inequality with `r_j(H)` and
`b_j(H)` exchanged. At `p=1/2`, set `M_i=r_i+b_i`, `Δ_i=r_i-b_i`.
Taking the smaller of the two right sides yields the explicit constraint

\[
2\le \sum_i 2^{-ij}M_i(G)M_j(H)
      -\left|\sum_i 2^{-ij}\Delta_i(G)\Delta_j(H)\right|.
\tag{2}
\]

This is a test of color alignment across complementary clique sizes, stronger
than keeping only the orientation average.

## Exact fixed-order thinning

For a critical avoider `C` on `n=R(k)-1`, take independent uniformly chosen
subsets `U,W` of fixed sizes `g,h` and put their induced graphs on disjoint
copies. The original subsets may overlap. Define

\[
\tau_i(n,g)=\binom{g}{i}/\binom{n}{i}\quad (i\le n),
\]

with value zero when `i>g` or `i>n`. Every specified `i`-clique survives
with probability `τ_i(n,g)`. Independence of the two subset draws gives,
for example,

\[
\mathbb E[r_i(C[U])r_j(C[W])]
=\tau_i(n,g)\tau_j(n,h)r_i(C)r_j(C).
\]

Substituting these factors in (1) or (2)'s **two pre-minimum orientations**
gives unconditional inequalities about the spectra of `C` whenever
`g+h≥n+1`. Take the minimum after averaging the two separate inequalities;
one must not factor the expectation of an absolute value. The same formulas
hold for independent draws from different fixed critical graphs with the
corresponding spectra. Drawing **disjoint subsets of the same original
vertex set** is a different, dependent experiment; indeed it cannot reach
`g+h≥n+1`. Independent Bernoulli thinning does not automatically preserve the
required total order either.

## What is new to this route, and what is already automatic?

The interface is independently colored edge by edge, unlike a lexicographic
product with a uniform color between two prescribed fibers. Thinning alone
only rescales a census. Here the extra fact is that *every* spliced coloring
at total order `R(k)` has a crossing witness, giving a convolution across
all complementary sizes `i,k-i`. This is a distinction from the methods in
`strategy.md` and `CrossScaleReview.md`, not a claim of literature novelty.

There is a sharp practical redundancy check. The existing biased one-vertex
obstruction (`BiasedExtension.md`) gives, for every critical `C` and `p`,

\[
r_{k-1}(C)p^{k-1}+b_{k-1}(C)(1-p)^{k-1}\ge1.
\]

Thus the **single term** `i=k−1` of the averaged splice is already at least
`h·τ_(k−1)(n,g)`, independently of the `h`-block spectrum and its color
orientation. In particular a full critical first block gives a bound `≥h`;
`h=1,g=n` recovers exactly the biased one-vertex test. More generally, if
`g+h≥n+1`, a union bound over the `k−1` vertices of a fixed clique gives

\[
\tau_{k-1}(n,g)\ge1-(k-1)(n-g)/n
                 \ge1-(k-1)(h-1)/n.
\]

Consequently `h(k−1)≤n` implies `h·τ_(k−1)(n,g)≥1`. In this range the
averaged inequality (1) is already forced by its one-vertex term. The
symmetric test applies to the other block. This redundancy claim concerns
the **averaged spectrum inequality**, not every sampled pair separately.

For `k≥3`, the crude color-blind upper envelope for (1) is

\[
U_p=\sum_i\binom gi\binom hj\max(p,1-p)^{ij}.
\]

At least one of `i,j` is at least two, so a given pair of internal vertex
sets cannot simultaneously be a red-red and blue-blue clique pair. This
proves the envelope without a spurious factor two. Its minimum is at `p=1/2`.
For comparable blocks with `log₂ g,log₂ h = c k+o(k)` and any fixed `c>0`,
its `i=k−1` term alone has logarithm `c k²+o(k²)` even at that minimum:
the cross-edge probability costs only `k−1` bits there. Thus replacing the
actual spectra by binomial counts cannot produce a useful contradiction at
exponential block orders. A large envelope says nothing about whether an
actual graph pair's exact expectation is small.

**Specific opportunity:** use two genuinely reduced independent blocks,
first discard choices where an endpoint term is already forced to be at
least one, then compare both color orientations using actual spectra or
proved spectral constraints. The deficit term in (2) can expose unfavorable
alignment that a total-count bound loses. Both (1) and (2) are aggregate
**lower** constraints on clique counts. They do not supply a smaller-clique
census upper bound or an asymptotic comparison between distant Ramsey scales.
