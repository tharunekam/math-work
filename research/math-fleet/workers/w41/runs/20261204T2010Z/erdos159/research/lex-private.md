# Private-optimal maximum sets: exact swap balances

This is a new analysis within the current investigation, not a claim of
literature novelty or a solution of `Erdos159.erdos_159`. The preceding
`skeptic.md`, `global-exchanges.md`, and `coupled-counting.md` were reviewed.
The known Petersen, affine-plane, Hoffman–Singleton, and even-cycle
obstructions are not being presented again as discoveries.

## 1. Optimization and notation

Let `G` be a finite simple C4-free graph. For a maximum independent set
`I`, let `S_I(q)=N(q)∩I` for `q∉I`, and let

`P_u(I)={q∉I : S_I(q)={u}}` for `u∈I`.

Write `J={u∈I:P_u(I)≠∅}`, `Z=I\J`, and
`S={u∈I:|P_u(I)|=1}`. Define

`rho(I)=|J|`, and `pi(I)=sum_{u∈I}|P_u(I)|`.

Choose `I` among **all maximum independent sets** to maximize `rho`,
and, among those, maximize `pi`. The order of these objectives is part
of the hypothesis. The main mixed-support restriction below uses only
the first objective. The secondary objective supplies a distinct
tie-case statement and must not be inferred from the first alone.

Every outside support is nonempty, every private fiber is a clique,
and its size is at most two. These are the preceding proved baseline
facts. No lower bound on `rho(I)` is assumed or concluded.

## 2. The complete one-swap formula

Fix `v∈J` and `x∈P_v(I)`. The set

`I'=(I\{v})∪{x}`

is independent and has the same cardinality, hence is also maximum.
For `u∈I\{v}`, define the eligible two-support set

`A_u(v,x)={q∉I : S_I(q)={u,v}, q is not adjacent to x}`,

and define `D_u(x)=P_u(I)∩N(x)`. Then the exact identities are

`P_u(I')=(P_u(I)\N(x)) ∪ A_u(v,x)` for `u≠v`,

`P_x(I')={v} ∪ (P_v(I)\{x})`.

The unions displayed here are disjoint. To verify completeness, the
only old vertex of `I` that becomes outside is `v`; independence of `I`
makes its new support exactly `{x}`. For every other vertex that remains
outside, its new support is its old support with `v` removed and with
`x` added precisely when it is adjacent to `x`. This gives exactly the
two possibilities `{u}` and `{u,v}` in the first formula. For the
second formula, nonempty old support forces an old outside vertex
with new support `{x}` to have old support `{v}`. Such vertices are
adjacent to `x` because `P_v(I)` is a clique.

In particular **the old root `v` and the new root `x` contribute the
same private-fiber cardinality and the same positivity count**.

C4-freeness implies `|A_u(v,x)|≤1` because two vertices cannot have
both `u` and `v` as neighbors. It implies `|D_u(x)|≤1` because two
vertices of that set would be distinct common neighbors of `u` and
`x`, which are distinct. Write these cardinalities as `a_u,d_u`.

## 3. Positivity gains and losses, including simultaneous changes

Define

`Gain(v,x)={u∈Z : a_u=1}`,

`Loss(v,x)={u∈S\{v} : d_u=1 and a_u=0}`.

The complete positivity accounting is:

| Old fiber size | Change in positivity |
| --- | --- |
| 0 | gains one exactly when `a_u=1` |
| 1 | loses one exactly when `d_u=1` and `a_u=0` |
| 2 | cannot lose positivity, since `d_u≤1` |

A singleton can lose its old private vertex and simultaneously gain
the eligible two-support vertex. When `d_u=a_u=1`, it stays positive
and **does not belong to `Loss`**. Omitting this qualification would
give an incorrect exact balance.

The swap formula therefore gives

`rho(I')-rho(I)=|Gain(v,x)|-|Loss(v,x)|`.

Optimality of `rho(I)` proves the exact capacity restriction

`|Gain(v,x)| ≤ |Loss(v,x)|`.                                      (L1)

This is stronger than merely counting all singleton representatives
adjacent to `x`: a singleton is not available to pay for a zero-fiber
gain if it acquires a replacement private vertex in the same swap.

The full private cardinality changes by

`pi(I')-pi(I)=sum_{u≠v} a_u - sum_{u≠v} d_u`.

If the two sides of (L1) are equal, then `rho(I')=rho(I)` and secondary
optimality gives

`sum_{u≠v} a_u ≤ sum_{u≠v} d_u`.                               (L2)

L2 is not asserted when the primary score decreases, or when only
primary optimality has been assumed.

## 4. A quantitative mixed-two-support consequence

Choose any representative `p_v∈P_v(I)` for every `v∈J`. These are
distinct. Let `R={p_v:v∈J}`, `R_S={p_v:v∈S}`, and let `H=G[R]` be
the actual induced representative graph. Set `s=|S|` and `e=e(H)`.

Let `M` consist of outside vertices whose support has exactly two
roots, one in `J` and one in `Z`. For `q∈M`, denote its unique positive
root by `v(q)`. Let `M_0` consist of those `q` not adjacent to `p_v(q)`.

For a fixed `v∈J`, the members of `M_0` with positive root `v` are
in bijection with `Gain(v,p_v)`: the remaining root is zero-private,
and pair uniqueness gives exactly one vertex for each eligible root.
Every root in `Loss(v,p_v)` is singleton-private and its selected
representative is adjacent to `p_v`. Summing (L1) therefore proves

`|M_0| ≤ sum_{v∈J}|Loss(v,p_v)|`
`      ≤ sum_{x∈R} |N_H(x)∩R_S|`
`      = 2e(H[R_S]) + e_H(R_S,R\R_S)`
`      ≤ 2e`.                                                  (M0)

The middle expression is an exact directed-edge budget: an edge
between singleton representatives is counted twice, and an edge
from a singleton representative to another representative once.

If `q∈M\M_0`, then `q`, `v(q)`, and `p_v(q)` form a triangle.
The existing private-charge proof forces the private fiber of
`v(q)` to be a singleton, and at most one outside vertex can charge
the same root/representative pair. Consequently

`|M| ≤ s + 2e`.                                                (M)

There is also a combined version. Let `Q_J` be all outside vertices
with at least two `I`-neighbors and with their whole support in `J`.
The near-representative vertices from `Q_J` and `M` are jointly
injectively charged to the same `s` singleton roots. The remaining
`Q_J` vertices charge injectively to representative edges, as in the
existing private-charge proof. The remaining `M` vertices are `M_0`.
Thus

`|Q_J|+|M| ≤ s + e + sum_{x∈R}|N_H(x)∩R_S| ≤ s+3e`.            (C)

No disjointness of these **charge budgets** is assumed; the separate
upper bounds are added. The vertex families `Q_J` and `M` themselves
are disjoint by their support definitions. In the triangle-free case
the singleton-charge term vanishes because the near triangles do not
exist; the directed singleton-edge term still counts both orientations.

## 5. A sharp obstruction to deleting the factor two

On the 7-cycle with cyclic order

`0,3,6,2,5,1,4,0`,

take `I={0,1,2}`. Its private fibers are
`P_0={3}`, `P_1=∅`, and `P_2={6}`. The representatives `3,6`
have exactly one edge. The two mixed vertices `4,5` avoid their
respective representatives, so `|M_0|=2=2e`, whereas `e=1`.

This `I` is globally private-optimal. Every maximum independent set
of a 7-cycle has size three; its cyclic gaps have sizes `2,2,3`.
The gap of size three produces exactly two singleton-private roots,
and the other gaps produce the two shared-neighbor vertices. Hence
every maximum set has score `(rho,pi)=(2,2)`.

The graph is not presented as a new construction. It is a direct
counterexample to the tempting strengthened estimate `|M_0|≤e` in
this new exchange argument.

Secondary optimality also has a concrete independent role. In the
five-vertex graph with edges
`02,04,13,14,24` (a triangle with a length-two attachment), `I={0,1}`
is maximum and has the maximal primary score two, but total private
count two. Swapping root `1` for its private vertex `3` gives
`I'={0,3}` with the same primary score and total private count three.
Therefore a tie-case claim about `pi` cannot follow from `rho`
optimality alone.

## 6. Equal-size exchanges confined to zero-private roots

An additional exact restriction uses only primary optimality. Let
`T⊆Z`, let `K⊆V\I` be independent with all its `I`-neighbors in `T`,
and suppose `|K|=|T|`. Then `I'=(I\T)∪K` is another maximum set.

Let `L_K` be the set of distinct `q∈K` for which some `t∈T` has
exactly the single neighbor `q` inside `K`. That removed root `t`
is a private vertex of `q` in `I'`. Removing `T⊆Z` destroys no
old positive root, so private optimality forces

`|L_K| ≤ #{v∈J : P_v(I')=∅}`.                                (Z)

Each surviving root on the right has lost all of its old private
vertices. For any fixed old representative `p_v`, this requires a
neighbor of `p_v` in `K`. The representative cannot itself belong
to `K`, since it is adjacent to the surviving root `v`. Thus the
right side is at most the number of old representatives touched
by `K`. This is a capacity restriction on equal exchanges, not
an assertion that such exchanges or leaf witnesses always exist.

## 7. Finite verification and limits

The reproducible checker is `lex_private_check.py`, importing the
unchanged enumeration routines in `skeptic_exhaustive.py`. It checks
the complete one-swap fiber identities for every maximum set, not
only for optimized ones. It then checks L1 on primary-optimal sets,
L2 on lex-optimal ties, M0 and C for representative choices, and Z
against every competing maximum set whose removed roots are all zero.

The completed pilot and extended runs passed. The final receipt is
produced by `python3 .../research/lex_private_run.py`; it binds the
exact command, both source hashes, Python version, UTC timestamps,
stdout/stderr, result hash, and actual process exit status. The final
run enumerates all 172,037 labeled C4-free graphs on 1–7 vertices,
adds three specified examples, and checks 400 deterministic samples
on 8–16 vertices. Exact counters appear in `lex_private_results.json`
and `lex_private_receipt.json`; samples are not exhaustive at those
larger sizes.

The stronger combined guess `|Q_J|+|M|≤s+2e` was also challenged by
the finite search. No counterexample was found in the completed
extended run, but no proof is supplied and that guess is **not used**.

The proved balances constrain how zero-private roots can gain a fiber
under exchanges with positive roots. They do not force a positive
fraction of private roots, control all supports contained in `Z`, or
control mixed supports of size at least three. If `J=∅`, the mixed
one-swap consequence is vacuous. No hard-regime hypothesis has been
invented to bypass that gap, and no fixed exponent improvement is
inferred. These are hand proofs and finite checks, not Lean receipts.

## 8. Optional uniqueness statistic on the same finite families

A separate 3.9-second counting pass, `lex_private_unique_stats.py`,
reused exactly the already checked exhaustive, specified, and sampled
graph families. It did not enlarge the search domain. A unique maximum
independent set has no private fiber: a private swap would produce a
different maximum set. The script checks this directly for each unique
winner before recording its ratio.

| Exhaustive order | Graphs with a unique maximum set | Largest `n/alpha` |
| --- | ---: | ---: |
| 1 | 1 | 1 |
| 2 | 1 | 1 |
| 3 | 4 | 3/2 |
| 4 | 17 | 4/3 |
| 5 | 176 | 5/3 |
| 6 | 2,137 | 2 |
| 7 | 41,560 | 7/4 |

Among the same 400 sampled graphs, 87 had a unique maximum set. The
largest observed ratio was `15/6=5/2`, with the complete adjacency list
and unique maximum set saved as the `sample_155_n15` witness in
`lex_private_unique_stats.json`. Its maximum-set uniqueness was checked
by complete enumeration of vertex subsets, despite the graph family
itself being sampled. This finite example rules out deriving
`alpha≥n/2` from uniqueness alone. It supplies no asymptotic construction
or bound, and no claim about hypothetical hard counterexamples with
additional minimum-degree or expansion requirements.
