# Coverage by witnesses for every critical edge

Let `G` be a finite simple C4-free graph of independence number `a`. Suppose
every edge is alpha-critical. Fix a maximum independent set `I`, write
`H=V(G)\I`, and give each edge `e=uv` one arbitrary independent witness
`D_e` of size `a+1` in `G-e`. Both endpoints belong to `D_e`, and its only
edge in `G` is `uv`. Write `C_e=D_e\{u,v}` and `B_e=C_e∩H`. The chosen
cores `C_e` have size `a-1` and avoid the closed neighborhoods of both
endpoints. The statements also apply to any subfamily of critical edges
when the counts and degree terms are restricted to that subfamily.

## What all the columns force

For each edge use both maximum sets `C_e∪{u}` and `C_e∪{v}` as columns of a
vertex-by-maximum-set incidence matrix, retaining multiplicities. Put
`c(w)=#{e:w∈C_e}` and `m=|E(G)|`. The sum of row `w` is exactly

```
d(w) + 2c(w).
```

The endpoint contributes once per incident edge and the core contributes
twice in each column pair containing `w`. In particular
`sum_w c(w)=m(a-1)`. For a probe edge's two maximum sets intersected with
`H`, the total neighborhood hits at `w` across all these columns is exactly
`sum_{v∈N(w)∩H}(d(v)+2c(v))`. This is an explicit degree-weighted lower
bound on hits whenever `N(w)∩H` is large.

The core itself yields a different coverage bound. Its residual set

```
R_e = V(G) \ N[C_e]
```

induces a clique. Any nonadjacent pair in the residual would join `C_e` to
give an independent set of size `a+1`. Both endpoints of `e` lie in `R_e`.
Because a K4 contains a C4, `R_e` induces exactly K2 or K3. Consequently
every vertex outside `C_e` except the endpoints and possibly one common
triangle vertex has a neighbor in `C_e`.

For `w∈H` put `S(w)=N(w)∩I`. Define `h(w)=#{e:N(w)∩B_e≠∅}`,
`t(w)=e(G[N(w)])`, and `s(w)=#{e:S(w)∩C_e≠∅}`. Then

```
h(w) >= m - d(w) - t(w) - c(w) - s(w),
s(w) <= sum_{i in S(w)} c(i),
t(w) <= floor(d(w)/2).
```

To see the first inequality, a missed edge-column with no old support root
in `C_e` has no core neighbor anywhere. Then `w` is in `C_e` or in `R_e`.
In the second case it is an endpoint or is adjacent to both endpoints of
`e`. The latter edges lie in `G[N(w)]`. This graph has maximum degree at
most one, since a vertex there with two neighbors in `N(w)` would share
both with `w`. This proves the last bound. The middle bound is the union
bound over old support roots. The triangle term vanishes for triangle-free
graphs. The same lower bound applies to `sum_e |N(w)∩B_e|`, because each
hit contributes at least one.

For any nonnegative weights `lambda_w` on any selected outside family `Q`,
multiply the pointwise bound by `lambda_w` and sum. One may take the maximum
of zero and the pointwise lower bound before multiplying. For example with
`lambda_w=|S(w)∩J|`, the upper bound from restricted trace coupling is
`|J| sum_e |B_e|`. The lower bound depends explicitly on the old support's
core occupancy through `s(w)`. Counting edges alone does not remove it.

If all valid witnesses are retained, a core with residual clique of size
`r` supplies a witness to each of its `binom(r,2)` edges. Let `n2,n3`
count distinct independent cores of size `a-1` with residual sizes two and
three. For a maximum set `M`, let `rho(M)` be the number of roots with
private neighbors. Deleting a positive root of `M` gives exactly one such
core. Conversely each core with residual size `r` gives `r` maximum sets
by inserting an endpoint from the residual clique. Hence

```
sum_{M maximum} rho(M) = 2 n2 + 3 n3,
|E(G)| <= n2 + 3 n3.
```

Each vertex `w` must occur as a positive root in at least `ceil(d(w)/2)`
distinct maximum sets, since every incident critical edge needs its other
endpoint private to `w` in some maximum set, and one private fiber has size
at most two. The triangle-free bound is `d(w)`. These constraints concern
the full family of maximum sets, whose size can grow quickly.

## A ten-vertex obstruction with every edge critical

Use the triangle `1–2–3–1` and three paths `0–4–5–1`, `0–6–7–2`, and
`0–8–9–3`. This connected subgraph is obtained by twice subdividing the
three edges incident with vertex 0 in K4. It is C4-free. Its independence
number is four, it has 16 maximum sets, and its largest primary score is
three. The set `I={1,4,6,8}` attains that score. Its positive roots are
`J={1,6,8}` with private fibers `P_1={2,3}`, `P_6={7}`, and `P_8={9}`.
The remaining root `4` is zero-private.

The outside vertex `w=0` has `N(w)=S(w)={4,6,8}`. Its support has one zero
root and two positive roots. Its outside degree is zero, so every outside
probe misses it, over every critical edge and every witness choice.
Moreover, the triangle rules out uniform occupancy `a/|V|=2/5` under any
probability distribution on maximum sets. The three triangle marginals sum
to at most one, whereas uniform occupancy would give `6/5`.

The following Python certificate enumerates only `2^10` vertex subsets.
It reconstructs all maximum sets, verifies primary optimality and C4
exclusion, and exhibits a valid size-three core for every edge. Each listed
core adjoined to its two endpoints has the required sole edge.

```python
from itertools import combinations

V = set(range(10))
edges = [(0,4),(4,5),(5,1),(0,6),(6,7),(7,2),
         (0,8),(8,9),(9,3),(1,2),(1,3),(2,3)]
cores = [(1,7,9),(2,6,8),(0,7,9),(2,5,9),(1,4,8),(0,5,9),
         (3,5,7),(1,4,6),(0,5,7),(4,6,8),(4,6,8),(4,6,8)]
E = {frozenset(e) for e in edges}
N = {v: {u for u in V if frozenset((v,u)) in E} for v in V}
assert all(len(N[x] & N[y]) <= 1 for x,y in combinations(V,2))
def independent(S):
    return all(not e <= S for e in E)
sets = [set(S) for k in range(11) for S in combinations(V,k)
        if independent(set(S))]
a = max(map(len,sets))
maxsets = [S for S in sets if len(S) == a]
def fibers(S):
    return {v: {u for u in V-S if N[u]&S == {v}} for v in S}
def score(S):
    return sum(bool(P) for P in fibers(S).values())
I = {1,4,6,8}
assert (a,len(maxsets),max(map(score,maxsets)),score(I)) == (4,16,3,3)
assert {v for v,P in fibers(I).items() if P} == {1,6,8}
assert N[0] == {4,6,8} and not (N[0]-I)
for e,c in zip(edges,cores,strict=True):
    D = set(e) | set(c)
    assert len(D) == a+1 and {f for f in E if f <= D} == {frozenset(e)}
print(fibers(I), len(cores))
```

## A triangle-free family with unbounded mixed support and zero hits

Fix `m0>=3` and twice subdivide every edge of `K_(m0+1)`, replacing it by a
path of length three. Write `e0=binom(m0+1,2)`. Distinct cycles have length
at least nine. A set selecting `k` original vertices can select at most one
internal vertex per original edge, except that edges with both endpoints
selected permit none. The maximum with that fixed selection of originals
is `e0+k-binom(k,2)`, attained by choosing one permitted internal on every
available path. Thus `a=e0+1`, and a maximum set selects one or two originals.

Every new edge is alpha-critical. To delete an outer edge of the path on
`u,v`, select both originals `u,v`, add the internal at the deleted outer
edge, and choose one permitted internal on every other original edge.
This gives `e0+2` independent vertices after deletion. For the middle edge,
select one original distinct from `u,v`, select both internals of the path
on `u,v`, and complete all other paths by one permitted internal each.

If the only selected original is `s`, the selected internals on its incident
paths are forced and lie near the other original endpoint. On the paths
between the `m0` outside originals, selecting an internal amounts to orienting
each base edge toward the selected end. Every one of these `binom(m0,2)`
selected internals is positive, witnessed by its unselected mate. The root
`s` has no private neighbor. The forced internal on `s–w` is positive exactly
when `w` has indegree zero among outside originals. At most one vertex has
indegree zero in a tournament, and a transitive tournament attains this bound.
Thus the best primary score in this class is `binom(m0,2)+1`.

If two originals `s,t` are selected, their common base path contributes no
selected internal, and each of its two unselected internals is private to
its nearest original. Every outside original now has at least two selected
nearby internals on its paths to `s,t`. The selected internals on those
paths have no private neighbors. The `binom(m0-1,2)` internals on outside
original pairs are positive as before. This gives score `binom(m0-1,2)+2`,
which is strictly smaller for `m0>=3`.

Use the transitive tournament and let `w` be its sink. All `m0` neighbors of
`w` in the subdivided graph are selected internals. Its support contains
`m0-1` positive roots on paths to outside originals and one zero root on
its path to `s`. Again `d_H(w)=0`, even though its mixed support grows
without bound. For `m0=3,4`, exact subset enumeration gives respectively
`(16,7,44,4)` and `(25,11,400,7)` for order, independence number, number
of maximum sets, and largest primary score.

These examples have minimum degree two. The growing-support example has
support of order `sqrt(a)`. A hypothetical hard H2 family also has a
large lower bound on `d_H(w)` from the graph's minimum degree and the
smaller permitted support. The examples show exactly why those additional
hypotheses must be used when deriving coverage from all critical witnesses.
