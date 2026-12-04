# What the regular and near-regular star conditions actually force

## Equal-size energy inequalities are automatic at degree width one

Suppose `G` has all degrees in `[a,a+1]`. Replace the incident neighbor set
at a vertex by another set of the same cardinality. If `R` are removed
neighbors and `A` are added neighbors, put `t=|R|=|A|`. The exact energy
change is

\[
\Delta\sum_vd(v)^2
 =2\left(\sum_{u\in A}d_G(u)-\sum_{u\in R}d_G(u)+t\right)\ge0.
\]

Thus every such graph already satisfies the minimum-energy requirement
for every legal equal-size star replacement, regardless of square-freeness.
For a `d`-regular graph the change is exactly `2t`. In that case the energy
condition contributes no additional restriction; only the requirement that
the current incident set be a maximum independent set of its conflict graph
can constrain edge-increasing replacements.

## Root degree bound

At a root `v`, let `I` be its retained directions. For distinct directions
`i,j`, write `a_ij=1` if the edge from `v+e_i` to `v+e_i+e_j` is retained.
If `v` and all its cube neighbors have degree `d`, then

\[
|I|=d,\qquad \sum_{j\ne i}a_{ij}=d-[i\in I].
\]

For `i,j∈I`, square-freeness prohibits `a_ij=a_ji=1`. Counting the arcs
leaving `I` therefore gives

\[
d(d-1)\le\binom d2+d(n-d),
\qquad 3d\le2n+1\quad(d>0).
\tag{1}
\]

This is the regular specialization of the standard neighbor-degree bound
`Σ_(u∈N(v)) d(u)≤n d(v)−binom(d(v),2)`, also used in the appendix of
Zhou et al., https://arxiv.org/abs/2611.27284v2. The bound itself is not
claimed as new.

## Exact scalable radius-two obstruction

For any odd integer `d≥3`, set

\[
b=\frac{d-1}{2},\qquad n=d+b=\frac{3d-1}{2}.
\]

Partition the directions into `I` of size `d` and `M` of size `b`. Keep
the root edges exactly in directions `I`. On the away-edge digraph:

* Orient the complete graph on `I` as a regular tournament, with outdegree
  `(d−1)/2` at every vertex. Explicitly, label `I` cyclically modulo `d`
  and orient `i→j` when `j−i mod d` lies in `{1,…,(d−1)/2}`.
* Put both arcs between each `i∈I` and each `j∈M`.
* Put no arcs within `M`.

Interpret these arcs as edges between levels one and two of the cube ball.
Every neighbor in `I` has degree

\[
1+(d-1)/2+b=d,
\]

and every neighbor in `M` has degree `d`. The root also has degree `d`.

This is a genuine square-free graph on the radius-two cube ball. Any square
contained in that ball contains the root, and if both root directions are
retained, the tournament has at most one of their two away edges.

The root conflict graph has an edge exactly where both away arcs are
present, so it is precisely `K_(d,b)` with sides `I,M`. Since `d>b`, `I`
is its **unique** maximum independent set. Thus arbitrary root-star edge
optimality holds, and the equal-size energy condition is vacuous except
for the unchanged set. The bound (1) is attained exactly.

Yet `d/n→2/3`. Therefore the one-root degree equations, all incident square
constraints, maximum-independent-set condition, and all equal-size energy
inequalities cannot alone force an asymptotic ratio of one half.

## Scope of the obstruction

The graph is only a radius-two pattern. Vertices at distance two need not
have degree `d`, and there is no assertion that these patterns extend to
regular graphs on entire cubes. Enforcing the same data compatibly at
further roots is exactly the missing information.

For a genuinely `d`-regular full cube graph, the defect identity would read

\[
\frac{D}{2^n}=\frac12\left((d-n/2)^2-n/4\right).
\]

At the locally feasible parameters above this formal expression is
`(d−1)(d−3)/32`, whose ratio to `n²` tends to `1/72`. This calculation
quantifies why a proof using only this local relaxation cannot establish
subquadratic defect. It is **not** the defect of a regular full-cube
construction: no such construction is provided.

No Lean certification of these statements is claimed in this note.
