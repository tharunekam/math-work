# A stronger exact-two-support charge budget

This separate note continues `lex-private.md` without changing that
checkpoint. It proves the stronger budget for **exactly two** support
vertices. The bound for arbitrary support size remains unresolved.
These are hand proofs and finite checks, not Lean verification or a
solution of `Erdos159.erdos_159`.

## 1. Precise statement

Use the notation of `lex-private.md`: `I` is a maximum independent set
of a finite C4-free graph, chosen to maximize the number of nonempty
private fibers. Let `J` be its positive-private roots and `Z=I\J`.
Select `p_v∈P_v(I)` for each `v∈J`; let `H` be the actual graph on
these representatives, `e=e(H)`, and let `s` count singleton-private
roots. No secondary optimality is needed.

Let `A` be the outside vertices whose support has size two and lies
entirely in `J`. Let `M` be those with exactly one support root in `J`
and one in `Z`. Partition `A∪M` into near vertices, which are adjacent
to a selected representative of one of their positive support roots,
and far vertices. Denote the near family by `N`, and the far parts by
`A_0⊆A` and `M_0⊆M`.

Then

`2|A_0|+|M_0| ≤ 2e`,                                         (T1)

and hence

`|A|+|M|+|A_0| ≤ |N|+2e ≤ s+2e`.                            (T2)

In particular the stronger unweighted estimate
`|A|+|M|≤s+2e` is valid. In triangle-free graphs `N=∅`, so the
stronger weighted estimate already gives the whole count directly.

## 2. Why a far two-support vertex blocks both orientations

For `q∈A_0` write its support as `{u,v}`. Both private representatives
avoid `q`. If `p_u,p_v` were nonadjacent, they and `q` could replace
`u,v`, enlarging `I`. Therefore `p_u p_v` is an edge of `H`. Different
members of `A_0` give different edges: private representatives are
injective in their roots, and two vertices cannot have the same
two-root support in a C4-free graph. Let `F` denote these distinct
edges, so `|F|=|A_0|`.

Recall the **actual** loss set from the exact one-swap formula.
`Loss(u,p_u)` contains a root `v` only if its private fiber is a
singleton, its private vertex is adjacent to `p_u`, and no eligible
two-support vertex replaces that private vertex after the swap.

The vertex `q` above avoids `p_u` and has support exactly `{u,v}`.
It therefore becomes a private vertex at `v` after the `u→p_u`
swap. Consequently `v` cannot belong to `Loss(u,p_u)`. If `v` was
not singleton-private, it could not have belonged to that loss set
in the first place. The same argument with `u,v` reversed excludes
`u∈Loss(v,p_v)`.

Thus **neither orientation of an edge in `F` is an actual loss**.
This argument does not require assuming the endpoints singleton;
it handles both possibilities explicitly.

## 3. Counting the remaining loss orientations

Every ordered pair `(u,v)` with `v∈Loss(u,p_u)` determines the
oriented representative edge `p_u→p_v`. This assignment is injective
on ordered root pairs. The preceding paragraph shows that its
underlying edge lies in `E(H)\F`. Every remaining edge has at most
two orientations, giving

`sum_{u∈J}|Loss(u,p_u)| ≤ 2(e-|A_0|)`.

The private-optimality balance from `lex-private.md` identifies the
far mixed vertices with zero-private gains, and proves

`|M_0| ≤ sum_{u∈J}|Loss(u,p_u)|`.

Combining these inequalities proves T1. Near vertices from both
families are jointly injectively charged to singleton roots, as in
the existing private-charge argument, so `|N|≤s`. Since the near
and far parts form a disjoint partition,

`|A|+|M|+|A_0| = |N|+2|A_0|+|M_0|`,

which proves T2. In particular, no near vertex has been counted
twice and no orientation of an excluded edge is reused as a loss.

The 7-cycle example already recorded in `lex-private.md` has no near
vertices, no `A_0`, and `|M_0|=2e=2`, so the factor two in T1 cannot
be reduced universally.

## 4. Why this does not settle the full stronger guess

If a far vertex has support size at least three, swapping just one
root out leaves at least two old support roots. Such a vertex does
not become a replacement private vertex. Its charged representative
edge therefore does not have the two-orientation exclusion above.

For arbitrary `Q_J` supported on positive roots, the previously
proved bound remains `|Q_J|+|M|≤s+3e`. No proof of `s+2e` for this
full family is supplied here. It would need an additional argument
involving larger neutral exchanges or a different capacity.

## 5. A fully checked failed counterexample family

The focused skeleton has roots `I={0,...,7}`, with positive roots
`0,1,2` and zero roots `3,...,7`. Their private representatives are
`8,9,10`, with only the representative edge `8--9`.

Its other outside vertices are:

| Vertex | Support in `I` | Extra representative adjacency |
| --- | --- | --- |
| 11 | `{0,1,2}` | none |
| 12 | `{0,3}` | none |
| 13 | `{1,4}` | none |
| 14 | `{0,5}` | `8` |
| 15 | `{1,6}` | `9` |
| 16 | `{2,7}` | `10` |

For this specified `I`, the full stronger guess would read `6≤5`.
However, `I` is not private-optimal. To test whether extra outside
edges could repair that defect without changing the support counts,
the checker considers **every** edge addition among vertices 11–16
that keeps the final graph C4-free.

Only nine of the fifteen possible added edges are individually
compatible with C4-freeness. Adding further edges cannot remove an
existing C4, so every valid completion is among their `2^9=512`
subsets. Exactly 73 subsets give C4-free graphs. Each still has
independence number eight and contains the specified `I`, whose
private score is `(rho,pi)=(3,3)`.

In 28 completions the globally optimal score is `(4,4)`; in 45 it
is `(5,5)`. Thus none of these 73 completions makes the intended
`I` satisfy even primary private-root optimality. The adjacency
description, all candidate additions, and witnesses are recorded
in `lex_two_support_results.json`. This rules out precisely this
finite completion family, not all extensions of the idea or all
counterexamples to the full stronger guess.

## 6. Reproduction and scope

`lex_two_support_check.py` verifies the oriented-loss exclusion and
T1–T2 for all representative choices of primary-optimal maximum
sets in the checked graphs. It also challenges the full stronger
guess separately under primary and under secondary-optimality
hypotheses; any counterexample is reported with its exact status.

The fixed run covers all labeled C4-free graphs through seven
vertices, the same 400 deterministic samples already checked in
the preceding note, and all 73 C4-free skeleton completions. It
enumerates maximum independent sets exactly for each graph. Run
`python3 .../research/lex_two_support_run.py` to produce the actual
exit-status receipt, source hashes, stdout/stderr, and result hash.

The completed run passed with actual exit status zero in 19.312 seconds
on Python 3.12.16. It checked 172,510 graphs, 564,940 maximum independent
sets, and 413,886 representative selections from 352,010 primary-optimal
sets. Across those selections, it checked 14,722 far positive two-support
vertices, the corresponding 29,444 excluded loss orientations, and 26,792
far mixed vertices. No counterexample to the full stronger guess was
found under either primary or secondary optimality; that absence is
finite evidence only and is not used in the proof of T1–T2.

The checker SHA-256 bound by the completed receipt is
`7c4def472e851fe9bb72c766d8b13fbf1bd9fded2e18abb6346c3a49b545de43`.

No existing Lean source, integration file, or earlier research
checkpoint was edited. No positive fraction of private roots,
asymptotic exponent gain, or root solution is inferred.
