# A half-density family with maximal limiting curvature inconsistency

This is an ordinary exact construction, with an independent finite checker.
It is not a Lean certificate. It shows that vanishing directional curvature
inconsistency is a sufficient condition that is not necessary for the
half-density conclusion, even for graphs approaching one half from above.
The construction is **not globally edge-count optimal**: the canonical
odd-face graph in the same dimension has strictly more edges. Its status
under all joint edge/degree-energy star replacements has not been established.

## Construction and absence of four-cycles

Let `n=d+1>=3`, with vertices `(z,x)` where `z` is one selector bit and
`x=(x_0,...,x_{d-1})` is a base-cube vertex. Retain edges with sign `+1`.
In selector slice zero use the flat alternating-layer graph, with signs

\[
F_i(x)=(-1)^{\sum_{k\ne i}x_k}.
\]

In slice one use the canonical odd-face graph, with signs

\[
O_i(x)=(-1)^{\sum_{k<i}x_k}.
\]

Both signs are independent of `x_i`, so they specify undirected edges.
Finally, retain selector edges exactly at even-parity base vertices:
their sign is `Z(x)=(-1)^{|x|}`.

Every two-face within the flat slice has exactly two retained edges. Every
two-face within the odd slice has sign product minus one, so cannot have
all four edges retained. A face involving the selector direction has its
two selector edges at adjacent base vertices, of opposite parity; exactly
one is retained. Thus no coordinate two-face is full. Every four-cycle of
a hypercube is such a face, so the graph is C4-free.

## Exact density and curvature parameters

The flat slice has `d*2^(d-2)` edges. In the odd slice, direction zero is
fully retained and every other direction is half retained, giving
`(d+1)*2^(d-2)` edges. There are `2^(d-1)` selector edges. Consequently

\[
e(H_n)=(2n+1)2^{n-3},\qquad
\rho(H_n)=\frac12+\frac1{4n}.
\]

For any pair of base directions, face products are always plus one in
slice zero and minus one in slice one. Its odd-face fraction is therefore
exactly `q_ij=1/2`. For a selector/base pair, direct multiplication gives

\[
Z(x)Z(x^{\oplus i})F_i(x)O_i(x)
 =-(-1)^{\sum_{k>i}x_k}.
\]

This is balanced when `i<d-1`, and constantly minus one when `i=d-1`.
Hence every coordinate pair except the selector/last-base pair has
odd-face fraction one half; the exceptional pair has odd-face fraction
one. With the parameters from `DIRECTION_CURVATURE_HALF_BOUND.md`,

\[
\boxed{\theta(H_n)=\frac12-\frac1{n(n-1)},\qquad
\chi(H_n)=\frac14-\frac1{2n(n-1)}.}
\]

Both parameters tend to their maximal possible values, while density
tends to one half from above. These formulas do not contradict the finite
weighted curvature inequality or any proposed hypothesis restricted to
global edge-count maximizers. Indeed, the canonical odd-face graph in
dimension `n` has `(n+1)2^(n-2)` edges, exceeding this construction by
`2^(n-3)>0`.

Conditioning on the single selector coordinate resolves the inconsistency:
each resulting slice has direction-constant curvature. This explains why
a criterion based on average conditional inconsistency can apply even
when the unconditional parameter is large. No general procedure for
finding a small sufficient selector set is asserted.

## Independent finite verification

Run:

```text
python3 w33-research/geodesics/check_curvature_selector.py
```

The checked receipt is `curvature-selector-checks.json`. For every
`n=3,...,10`, the script enumerates all edges and all coordinate two-faces,
verifies zero full faces, and checks the exact edge count, density, every
individual pair fraction, theta, and chi with rational arithmetic. The
receipt records the command, Python version, source digest, tested range,
individual counts, and an exit-status-zero result. This finite enumeration
supports the explicit argument above and is not a claim of optimality or
of joint star normalization.
