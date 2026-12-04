# A parity selector block defeats low-entropy coordinate conditioning

This is an ordinary finite construction and asymptotic obstruction to a
possible *sufficient premise*, not to the Erdős 86 conjecture. It strengthens
`CURVATURE_SELECTOR_OBSTRUCTION.md` from a single selector coordinate to a
linear-size block. It rules out small average conditional curvature variance
for all square-free near-half-density graphs under low-entropy axis-aligned
partitions. The constructed graphs are not global edge-count maximizers.

## The graph

Let `n=d+k`, `d>=2`, `k>=1`, and write vertices as `(x,y)` with `d`
base coordinates and `k` selector coordinates, each block separately
ordered. An edge sign of `+1` means the edge is retained. Define the flat
and odd signs on a Boolean cube by

\[
F_i(z)=(-1)^{\sum_{h\ne i}z_h},\qquad
O_i(z)=(-1)^{\sum_{h<i}z_h}.
\]

In a fixed `y`-slice use the base signs `F_i(x)` if `|y|` is even, and
`O_i(x)` if `|y|` is odd. In each selector direction `j`, use the sign

\[
T_j(x,y)=(-1)^{|x|}F_j(y).
\]

All edge signs are independent of their own coordinate, hence undirected.
Base faces at even-selector parity contain exactly two edges. Base faces at
odd-selector parity have negative product. Each selector-only face has
exactly two edges, since its signs come from a flat cube or its complement.
A mixed face has exactly one of its two selector edges: flipping the base
coordinate reverses `T_j`. No coordinate face is full, so the graph is
C4-free.

Exactly half of the `y`-slices use each base graph. The average base-edge
density is `1/2+1/(4d)`: the flat graph is half-dense and the odd graph has
density `1/2+1/(2d)`. Selector edges have density one half by averaging
over `x`-parity. Thus

\[
e(H_{d,k})=(2n+1)2^{n-3},\qquad
\rho(H_{d,k})=\frac12+\frac1{4n}.
\]

The canonical odd-face graph in dimension `n` has `(n+1)2^(n-2)` edges,
which is `2^(n-3)` more. Therefore these examples are not globally
edge-count optimal. Neither local joint star normalization nor any
extremal normalization is asserted.

## Exact curvature on an arbitrary restricted leaf

An axis-aligned leaf fixes an arbitrary subset of coordinates to arbitrary
values, leaving `d'` base directions and `k'` selector directions free.
Suppose `d'>=1` and `k'>=1`. These conditions imply leaf dimension at least
two. Compute the odd-face fraction separately for each pair of free
directions within the leaf:

* Every base pair has face product `(-1)^|y|`. At least one selector bit
  remains free, so its odd-face fraction is exactly one half.
* Every selector pair has constant plus-one product. Its odd-face
  fraction is zero.
* For a base direction `i` and selector direction `j`, its product is
  `-F_i(x)O_i(x)=-(-1)^(sum_{h>i} x_h)`. It is balanced if some higher
  base direction remains free. If no higher base direction remains free,
  its product is constant, with value depending on the fixed bits.

Consequently all base pairs and precisely the cross pairs not using the
largest remaining base coordinate are balanced. All other pairs are
constant. If `q` denotes the within-leaf odd-face fraction, the normalized
conditional curvature variance is the mean of `q(1-q)` over its direction
pairs. This gives the exact formula

\[
\boxed{\chi_{\rm leaf}
 =\frac{\binom{d'}2+(d'-1)k'}{4\binom{d'+k'}2}
 =\frac{(d'-1)(d'+2k')}{4(d'+k')(d'+k'-1)}.}
\]

It is independent of all fixed coordinate values and all fixed index sets
with the stated free block sizes. Because every pair fraction is `0`,
`1/2`, or `1`, the corresponding conditional inconsistency `theta_leaf`
equals `2 chi_leaf`. If one free block is empty and leaf dimension is at
least two, all pair products are constant and both parameters are zero.
For smaller leaves define their average pair parameters to be zero; this
convention has no effect in the following limit.

## Obstruction for arbitrary axis-aligned partitions

Take `d/n -> 1/2` and `k/n -> 1/2`. For each `n`, partition the cube into
arbitrary disjoint axis-aligned subcubes. The uniformly random vertex
selects its leaf with probability equal to the leaf's size divided by
`2^n`. Write `t` for its codimension and assume `E[t]=o(n)`.

Markov's inequality gives `t/n -> 0` in probability. Each leaf fixes at
most `t` base coordinates and at most `t` selector coordinates, hence
`d'/n -> 1/2` and `k'/n -> 1/2` in probability. With probability tending
to one both free blocks are nonempty, and the exact formula gives

\[
\chi_{\rm leaf}\longrightarrow\frac{3}{16}
\quad\hbox{in probability}.
\]

Since `0<=chi_leaf<=1/4`, this convergence also holds in mean. Explicitly,
for every `delta>0`, the mean absolute error is at most `delta` plus
`(1/4) P(|chi_leaf-3/16|>delta)`. Therefore

\[
\boxed{\mathbb E_{\rm vertex}\chi_{\rm leaf}\to3/16,
\qquad \mathbb E_{\rm vertex}\theta_{\rm leaf}\to3/8.}
\]

This applies to a fixed `o(n)` selector set, to adaptive coordinate-query
decision trees, and to arbitrary subcube partitions, as long as the stated
mean codimension hypothesis holds. For a uniform vertex, a leaf of
codimension `t` has probability `2^-t`, so its Shannon entropy in bits is
exactly `E[t]`. The obstruction does not exclude more general measurable
partitions, a non-coordinate change of variables, or a special property
restricted to global edge-count maximizers.

## Independent finite check

```text
python3 w33-research/geodesics/check_parity_selector_block.py
```

The checker directly enumerates retained edges, squares, and within-leaf
curvature fractions for every ternary coordinate assignment (free, fixed
zero, fixed one) in the listed examples through `n=8`. It compares the
measured pair fractions and conditional variance to the exact formulas,
including degenerate leaves. `parity-selector-block-checks.json` records
the source digest, command, Python version, case counts, and exit zero.
This is independent finite corroboration; the asymptotic obstruction
follows from the displayed formulas and Markov's inequality.
