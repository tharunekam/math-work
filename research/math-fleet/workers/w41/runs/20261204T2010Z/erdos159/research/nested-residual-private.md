# Private neighbors after replacing the zero-private part of a maximum set

Let `G` be a finite simple C4-free graph. For a maximum independent set
`I`, a private neighbor at `v in I` is a vertex outside `I` whose unique
neighbor in `I` is `v`. Write `rho_G(I)` for the number of roots in `I` with
at least one private neighbor. Choose `I` to maximize `rho_G` among maximum
independent sets. Write `J` for its positive roots, `Z=I\J`, `j=|J|`,
`z=|Z|`, and `U=V(G)\N[J]`. We identify `U` with its induced graph where
appropriate. The following hand proofs apply to every maximum set `K` of
`U`. The original fixed-exponent bound remains open.

## An exact trade between the old and new private fibers

The set `Z` is maximum in `U`. Any independent set in `U` can be joined
to `J`, and `Z` itself has size `|I|-|J|`. Thus `|K|=z` and `J union K`
is a global maximum set. Moreover, `Z` is frozen inside `U`. An outside
vertex in `U` avoids `J`, so it has a neighbor in `Z` by maximality of
`I`. A unique such neighbor would be a positive root of `I` belonging
to `Z`, which is impossible. Every vertex of `U\Z` therefore has at
least two neighbors in `Z`.

For `v in J`, define `R_v={q outside J : N(q) intersect J={v}}`.
Let `B(K)` consist of those `v in J` for which every member of `R_v`
has a neighbor in `K`. Call these old roots saturated. For each `k in K`
the private fiber at `k` in `J union K` equals its private fiber in `U`
relative to `K`. A vertex private at `k` avoids `J`, and hence lies in `U`.
Conversely every local private vertex avoids `J` by membership in `U`.
The global private fiber at an old root `v in J` equals `R_v\N(K)`
directly from the unique-neighbor definition. These identities give

    rho_G(J union K) = rho_U(K) + j - |B(K)|.

Primary optimality of `I` now gives

    rho_U(K) <= |B(K)| <= j.                                   (1)

Equality in the first inequality is equivalent to `J union K` also being
primary-optimal in `G`. In particular, the largest private-root count
among all maximum sets of `U` is at most `j`. Repeating the operation,
choosing a fresh primary optimum in each induced graph, gives a
nonincreasing sequence of optimal private-root counts. At a positive
step the independence number drops by exactly that step's count. The
iteration can reach a nonempty graph with optimal count zero. A six-cycle
already has that property. The argument uses no criticality assumption
on the residual graphs.

## Capacity for one old root

Put `A=Z\K`, `T=K\Z`, and `t=|A|=|T|`. For each `v in J` consider

    V_v(A) = {q in R_v : N(q) intersect Z is contained in A}.

Every vertex here avoids `K intersect Z`. It survives as a private
neighbor at `v` precisely when it avoids `T`. For the others, the sets
`N(q) intersect T` are nonempty and pairwise disjoint within this fixed
`V_v(A)`. Indeed, two distinct candidates adjacent to one `b in T`
would share both the root `v` and `b` as neighbors. These are distinct
vertices, since `T` is contained in `U`. Consequently

    |V_v(A)| <= t + |P_v(J union K)| <= t + 2.                 (2)

Here private fibers of a maximum set are cliques, by the two-for-one
exchange. A clique of three private neighbors together with its root
contains a C4. If `v` is saturated, (2) sharpens to `|V_v(A)|<=t`.
Its entire old private fiber belongs to `V_v(A)` since it avoided `Z`.
The disjointness argument applies separately to each `v`. The examples
below show that the same `b in T` may be used for arbitrarily many
different saturated roots.

## Which exchanged roots can gain private neighbors

For each `b in T` write `S_b=N(b) intersect Z`. This lies in `A` by
independence of `K` and has size at least two since `Z` was frozen in `U`.
Distinct `S_b` share at most one root. In particular `t<=binom(t,2)` when
`t>0`, so every nontrivial substitution requires `t>=3`.

Define the unused old-root pair budget and the number of removed roots
with a single new neighbor by

    D_A = binom(t,2) - sum_(b in T) binom(|S_b|,2),
    L_A = |{x in A : |N(x) intersect T|=1}|.

Then the private fibers of the newly inserted roots satisfy the stronger
cardinality bound

    sum_(b in T) |P_b^U(K)| <= L_A + D_A.                     (3)

A private neighbor at a member of `T` that lies in `A` has exactly one
neighbor in `T`. Conversely, each root counted in `L_A` lies in one such
fiber because it has no neighbors in `K intersect Z`. Every other private
neighbor `q` counted in (3) lies in `U\(Z union T)` and avoids
`K intersect Z`. Its old support is wholly contained in `A` and has size
at least two. Choose a pair of that support. Two candidates cannot use the
same pair, and no chosen pair can belong to any `S_b`, by C4-freeness.
At most `D_A` such candidates exist. Each private vertex contributes once.

The surviving old roots in `K intersect Z` contribute at most `z-t`
positive roots. Combining (1) and (3) gives

    rho_U(K) <= min(|B(K)|, z-t+L_A+D_A).                     (4)

For the smallest possible nontrivial exchange, `t=3`, the three distinct
supports on `A` are its three two-element subsets. A three-element support
would prevent either other support from using two points of `A`. All
three removed roots have two neighbors in `T`, and no pair remains unused.
Thus `L_A=D_A=0`, and every positive root of `K` belongs to `K intersect Z`.

## A family separating individual capacity from aggregate capacity

For each `m>=1`, take the six-cycle with vertices `0,...,5` in cyclic order.
At vertex `1` attach `m` paths `1--q_i--v_i`, pairwise disjoint off `1`.
This graph is connected and C4-free. Its independence number is `3+m`.
The cycle permits at most three chosen vertices and each pendant pair
permits at most one. The upper bound is attained using `0,2,4` and all
`v_i`.

Every maximum set therefore uses an alternating cycle triple and one
vertex from each pendant pair. For the even triple, all `2^m` choices are
allowed. Each selected pendant vertex has its partner as a private
neighbor. The three other cycle vertices each meet two selected cycle
vertices, so none is private at a cycle root. These maximum sets all have
exactly `m` positive roots. For the odd triple containing `1`, every
pendant choice must be `v_i`, and each `q_i` sees both `1` and `v_i`.
The unselected cycle vertices again see two cycle roots. This last maximum
set has private-root count zero. This classifies all `2^m+1` maximum sets.

Choose `I={0,2,4} union {v_i : 1<=i<=m}`. Then `J` consists of the `v_i`,
`U` is exactly the cycle, and `K={1,3,5}` gives `t=3` and `rho_U(K)=0`.
Every old positive root is saturated by the same member `1 in T` hitting
its sole candidate `q_i`. The number of saturated roots can thus be
arbitrarily large for the fixed exchange size three. This also shows
that the `t>=3` threshold is sharp.

A separate connected 19-vertex example gives strict inequality even
with a positive residual score. Its edge and vertex lists and direct
exhaustive certificates are in `residual_private_results.json`, entry
`connected_strict_positive_nineteen`. For

    I = {0,2,4,6,9,12,14,16,18},   J = {6,16},
    K = {1,3,5,8,10,13,15},

there are eight maximum sets and the maximum primary score is two. Both
old roots saturate and vertex `13` is the unique positive root in the
substituted maximum. Thus `0<rho_U(K)=1<2=|B(K)|`. The graph is formed
by adding the edge `0--8` between the eight-vertex `m=1` graph and a
relabeled 11-vertex graph. The latter was located at sample 796 in a
Python `random.Random(159464)` search on orders 8 through 14. Its exact
edge list fixes it independently of the search, and the checker verifies
all subsets for the explicit graphs.

## Finite verification

Run `python3 residual_private_run.py` in this directory. The receipt
records the actual command, source hashes, timestamps, stdout, stderr,
and exit status. The run passed with exit zero and empty stderr. It
covered all 8,597 labeled C4-free graphs on one through six vertices,
plus the first five pendant-path examples and the specified 11- and
19-vertex graphs. In total it enumerated 23,392 maximum sets, 17,059
primary optima and 17,192 residual substitutions. There were 133
nontrivial substitutions, 129 with exactly three removed roots, six
with positive residual score and two with a positive score strictly
below the number of saturated roots.

The checks enumerate maximum sets independently inside each residual
and compare them with all global maxima containing `J`. They verify
actual private-fiber membership, (1)-(4), the frozen condition, and the
complete edge lists for the examples. The unrestricted counting problem
still requires an upper bound on the number of mixed support vertices
when the number of deleted zero-private roots and the attainable residual
scores both grow.
