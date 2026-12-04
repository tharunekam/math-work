# Trace coupling on a chosen exchange boundary

Let `I` be an independent set of size `a` in a finite C4-free simple graph,
and put `H = V(G) \ I`. Fix disjoint `J,Z ⊆ I`, an arbitrary set of probe
vertices `B ⊆ H`, and a counted family `Q ⊆ H`. Write

```
x_q = |N(q) ∩ J|,   z_q = |N(q) ∩ Z|,   d_B(q) = |N(q) ∩ B|.
```

The following bounds hold even when `B` and `Q` intersect.

```
sum_{q in Q} x_q d_B(q) <= |J| |B|,
sum_{q in Q} z_q d_B(q) <= |Z| |B|.
```

For the first bound, fix `b ∈ B`. The `J`-traces of the vertices
`q ∈ Q ∩ N(b)` are pairwise disjoint. If two such vertices shared an anchor
`i ∈ J`, then the distinct vertices `b` and `i` would have two common
neighbors. Thus the sum of their trace sizes is at most `|J|`. Sum over `b`
and count each incidence at its endpoint `q`. Replacing `J` by `Z` gives
the second bound. The single-probe bound is the scope of the checked
`neighbor_trace_card_sum_le` in `C4TraceCoupling.lean`. The displayed
double-counted forms are hand deductions from it.

More generally, if every member of `Q` has `x_q >= r` and `d_B(q) >= h`,
then `r h |Q| <= |J| |B|`. Applying this inequality to the concentrated
mixed family in `expansion-exchanges.md` requires a lower bound on its
number of incidences with the chosen probes.

## A critical witness misses its own distinguished endpoint

Let `uv` be an alpha-critical edge with `u ∈ I` and `v ∈ H`. A witness `D`
is an independent set of size `a+1` in `G-uv`. Both endpoints must belong
to `D`, since otherwise `D` would have been independent in `G`. The only
edge of `G[D]` is `uv`. Set `B = D \ (I ∪ {v})`. For every `b ∈ B`, an
edge `vb` would be a second edge of `G[D]`. Hence

```
d_B(v) = 0.
```

This identity persists for a witness chosen to maximize overlap with `I`.
Summing over distinguished mixed vertices `v` would require cross incidences
`d_{B_v}(w)` for other mixed vertices `w`, together with control of repeated
visits by different witnesses.

## A primary-optimal maximum set and a boundary with zero coverage

Take the tree on vertices `0,1,2,3,4,5,6` with edge set

```
{0,4}, {0,5}, {1,5}, {1,6}, {2,6}, {3,6}.
```

It is connected and has six edges, hence is C4-free. Its independence number
is four. The disjoint edges `04,15,26` force any independent set to take
at most one endpoint from each, with vertex `3` the only unmatched vertex.
Equality requires `3`, which excludes `6` and forces `2`. Choosing one of
`0,4` and one of `1,5` then gives exactly three possibilities, because `0`
is adjacent to `5`. Their private fibers are listed below. Blank fibers are
empty, and the primary score is the number of roots with a nonempty fiber.

| Maximum independent set | Nonempty private fibers | Primary score |
| --- | --- | ---: |
| `{0,1,2,3}` | `P_0={4}` | 1 |
| `{1,2,3,4}` | `P_1={5}`, `P_4={0}` | 2 |
| `{2,3,4,5}` | `P_5={1}` | 1 |

For the unique primary-optimal set `I={1,2,3,4}` we have `J={1,4}` and
`Z={2,3}`. The sole mixed vertex of support at least three is `6`, whose
support is `{1,2,3}`. The competing maximum set `I'={0,1,2,3}` gives
`B=I'\I={0}`. Its outside boundary `W=N(B)\(I ∪ B)={5}` is nonempty,
whereas `d_B(6)=0` and `6 ∉ W`. This example refutes an unconditional
positive hit rate based on C4-freeness, primary optimality, and the presence
of a nonempty neutral-exchange boundary. Its minimum degree is one. The
growing expansion required of a hypothetical hard counterexample would
have to enter any additional coverage theorem.

The maximum-set enumeration, all private fibers, `B`, `W`, the mixed family,
and common-neighbor uniqueness were also checked independently by a direct
Python enumeration of all `2^7` vertex subsets.

## What the full outside set yields at the proposed power scale

Take `B=H`, put `m=|H|`, and suppose `Q` consists of mixed vertices with
support size at most `K`. Minimum degree `delta` gives
`d_H(q) >= delta-K` for these vertices. Since each has `x_q >= 1`, when
`delta >= K` the first double-counted inequality gives

```
(delta-K) |Q| <= |J| m.
```

For `3/2 < p < 2`, the necessary concentration in (H2) allows
`|Q|` of order `|J| a^(p-1)`, with `K` of order `a^(2-p)`. The
minimal-counterexample expansion gives `delta` at least of order
`a^(p-1)`, which dominates this cutoff. Using these guaranteed scales yields
a lower bound for `m` of order `a^(2p-2)`. Since `2p-2 < p`, an outside set
of order `a^p` is consistent with that bound. This calculation identifies
the specific loss in the degree-coupling argument for (H1)-(H2). A
contradiction would require stronger multiplicity or structure in the actual
hard regime. The unrestricted Ramsey exponent remains open in this work.
