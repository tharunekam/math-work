# Independent check of the heterogeneous thinning inequality

The hand argument holds for a maximum independent set `I` of a finite
C4-free graph, a nonempty outside family `B` of size `m`, probabilities
`0<t_i<=1`, and `0<r<=min_{b∈B} h_b`, where `h_b=prod_{i∈S(b)} t_i`.
The specialization `r=1/(4 sqrt(m))` requires the same feasibility condition.

Conditional on all anchors in `S(b)` being sampled, a fresh independent coin
with success probability `r/h_b` gives marginal retention probability `r`.
For adjacent `b,c`, the joint probability is `r² / prod_{i∈S(b)∩S(c)} t_i`.
There is at most one shared root. At a fixed `b`, each of its support roots
`i` can contribute to at most one adjacent `c`, since `b,i` can have at most
one common neighbor. Counting the positive excess at both endpoints bounds
the expected number of surviving edges by

```
e(G[B]) r² + (r²/2) sum_b sum_{i∈S(b)} (1/t_i-1)
<= e(G[B]) r² + (r²/2) sum_b (1/h_b-1)
<= e(G[B]) r² + m(r-r²)/2.
```

The first inequality follows by expanding `prod_i [1+(1/t_i-1)]`; all
higher-order cross terms are nonnegative. The excess coefficient is sharp
for this general class. Take a triangle, `I` equal to one vertex, `B` its
two other vertices, and the one anchor probability equal to `r`. Both
retained vertices occur together with probability `r`, and the edge excess
is `r-r²=m(r-r²)/2`.

For each sampled outcome, deleting one endpoint of every retained edge
leaves an independent set of size at least the retained vertex count minus
the retained edge count. All its old supports lie in the sampled anchors,
so its union with the unselected part of `I` is independent. Taking
expectations proves

```
m(r+r²)/2 - e(G[B])r² <= sum_i t_i.
```

The graph bound `e(G[B])<=m^(3/2)` at `r=1/(4 sqrt(m))` gives a left side
at least `sqrt(m)/16+1/32`. Thus the stated `sqrt(m)/16` follows. For a
partition `I=J⊔Z` choose `t_i=1` on `J` and `t_i=r^(1/D)` on `Z` with
integer `D>=1`. Every vertex with at most `D` zero neighbors then meets
the eligibility lower bound, including vertices with none. Writing
`j=|J|`, `z=|Z|`, either `sqrt(m)<=32j` or `sqrt(m)/32<=z r^(1/D)`.
The second case gives `m^((D+1)/(2D))<=32z/4^(1/D)`. It follows that

```
m <= max((32j)^2, (32z)^(2D/(D+1))).
```

This covers the whole range from zero to `D` in one estimate, without
partitioning by exact support size. The exponent still approaches two as
`D` grows. For `D=0`, take every `J` root with probability one and let the
probabilities on `Z` tend to zero to obtain `sqrt(m)/16<=j` separately.

## Independent finite check

From this directory run

```
python3 -B heterogeneous_thinning_check.py > heterogeneous_thinning_results.json
```

The run used Python 3.12.16 and returned exit zero. The checker enumerates
all labeled C4-free graphs through four vertices and three specified
five- or seven-vertex inputs. It enumerates all maximum sets and all nonempty
outside subfamilies in those graphs. It computes exact rational probabilities
by enumerating the selected anchors, then every possible retained subset of
the eligible vertices. For each outcome it constructs the exchanged
independent set and checks its cardinality. It checks every edge marginal
against the shared-anchor formula before comparing the total excess with
all three derived upper bounds.

| Checked quantity | Count |
| --- | ---: |
| Graph inputs | 68 |
| Maximum independent sets | 141 |
| Outside families | 429 |
| Exact two-stage laws | 3462 |
| Positive-probability outcomes | 22756 |
| Laws with unequal eligibility products | 1230 |
| Edge marginals with a shared root | 266 |
| Positive edge-covariance checks | 239 |
| Nonzero total excess attaining the final cap | 82 |
| Zero-support partition specializations | 1746 |
| Specializations with varying zero-support sizes | 670 |

The finite checks use `fractions.Fraction`. The general exponent and its
constants are hand deductions. These files constitute research evidence
for the thinning inequality. The fixed-exponent Ramsey statement remains
open in this work.

| Saved file | SHA256 |
| --- | --- |
| `heterogeneous_thinning_check.py` | `3a97f0b3a6b27a0c7f0d490e5978d35cc0425ce47720f00f2c471c1d631406f3` |
| `heterogeneous_thinning_results.json` | `639d315a4a473a5ab7a58e840676c896eafe43e469addd3bf50169e4e061fd6e` |
