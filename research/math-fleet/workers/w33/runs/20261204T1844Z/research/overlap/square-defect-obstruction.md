# A checked obstruction to a local square-defect proof

## Scope

The full target `Erdos86.erdos_86` remains open. This note records a false
intermediate strengthening and an explicit counterexample. No claim of a
globally extremal graph, a new asymptotic density bound, or a Lean proof is made.

Let `n >= 2` and let `G` be a spanning square-free subgraph of `Q_n`. Write `m=e(G)`, `N=2^n`,
`a_0` for its empty coordinate squares, and `a_opp` for its coordinate squares
with exactly two retained opposite edges. Put `D=a_0-a_opp`.

## Why the sign of D is relevant

The square-counting identity in Lemma 2.4 of Zhou et al.,
<https://arxiv.org/html/2611.27284v2>, can be rewritten as

\[
 n^2(\rho-\tfrac12)^2+\operatorname{Var}_v(d_G(v))
   =\tfrac n4+\frac{2D}{N},\qquad
 \rho=\frac{2m}{Nn}.
\]

Here the variance uses a uniformly sampled vertex. In particular,

\[
 m\le \frac N4\left(n+\sqrt{n+8D/N}\right).
\]

For completeness, the counting proof is short: a square containing zero,
one, two adjacent, two opposite, or three retained edges contains respectively
zero, zero, one, zero, or two adjacent edge pairs. Summing gives
`sum_v choose(d_v,2)=(n-1)m-choose(n,2)2^(n-2)+D`. The displayed identity follows
by adding the degree sum and completing the square. This is a reexpression of
the published counting identity, not a claimed new theorem.

If one could select edge-maximizing graphs with `D=o(N n^2)`, the variance's
nonnegativity would yield the required upper density `1/2+o(1)`. In particular,
`D<=0` for those graphs would suffice. **This additional global statement has
not been established.** It does not follow merely from local optimality at
every vertex.

## Explicit false strengthening

The following assertion is false:

> Every square-free subgraph of a cube with edge density greater than one half
> which cannot be improved by replacing all incident edges at any one vertex
> satisfies `D<=0`.

The graph in `star-local-positive-D.json` has:

| Quantity | Exact value |
|---|---:|
| Dimension | 6 |
| Vertices | 64 |
| Retained edges | 124 |
| Ambient edges | 192 |
| Density | 31/48 |
| Empty squares | 6 |
| One-edge squares | 18 |
| Two adjacent-edge squares | 41 |
| Two opposite-edge squares | 5 |
| Three-edge squares | 170 |
| Four-edge squares | 0 |
| D | 1 |

Its degree histogram is `2:2, 3:21, 4:26, 5:13, 6:2`. The degree mean is `31/8`,
the mean squared degree is `505/32`, and the degree variance is `49/64`.
The counting identity checks exactly as
`1010 = 2*6*124 - 2*240 + 2*1`.

For **every** vertex `v` and **every** subset `S` of its six cube neighbors,
form `G(v,S)` by retaining all edges of `G` not incident to `v` and using exactly
the edges `v-w` with `w in S` at `v`. The independent verifier establishes

\[
 G(v,S)\text{ square-free}\quad\Longrightarrow\quad e(G(v,S))\le124.
\]

It checks all 4096 choices `(v,S)` by rebuilding the edge set and testing every
one of the 240 coordinate squares. Every four-cycle of a cube is a coordinate
square: in a closed four-edge walk, each coordinate is flipped an even number
of times; four distinct vertices force two distinct coordinates, each twice.
Thus the direct square test checks exactly the relevant property.

The example is **not** globally optimal: the cited paper records `ex(Q_6,C_4)=132`.
It refutes only the local optimality implication. A full proof through `D` must
exploit more than arbitrary single-vertex star replacements, or establish a
different globally valid estimate.

## Reproduction and provenance

Run:

```sh
python3 w33-research/overlap/verify_star_local_counterexample.py
```

The checker uses only Python's standard library, imports no search code, and
trusts no solver. It writes `star-local-verification-receipt.json` with exact
input/verifier hashes, the invocation, counts, and each vertex's maximum after
all legal star replacements. This is a finite independently checked witness;
it has not yet been certified by Lean's kernel.

The graph was generated with seed 5 by `star_local_counterexample.py` in
dimension 6, using greedy edge addition followed by locally maximizing the
lexicographic pair `(edge count, sum of squared degrees)`. The generator is
not needed to verify the witness.

A separate exploratory `search_trades.py` tests small equal-size trades from
Minamoto's published 304-edge `Q_7` witness, credited at the exact source URL in
that script and its receipt. It found four size-three trades, all preserving
`D=0`; this unsuccessful local search is not evidence of a universal statement.
