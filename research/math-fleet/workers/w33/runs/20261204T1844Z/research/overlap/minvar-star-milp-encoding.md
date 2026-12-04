# Exact finite encoding of the minimum-variance star condition

`minvar_star_milp.py` encodes a square-free cube graph which has positive
defect and density above one half, and is maximal under the lexicographic
star objective `(edge count, −sum of squared degrees)`. This is a finite
search model, not a completed nonexistence proof.

## Binary variables and legality

Use an edge variable for each cube edge and a wedge variable
`W(v;i,j)=E(v,i)E(v,j)` for every pair of directions at every vertex. The
usual three linear inequalities enforce each binary product exactly.
Every coordinate square has the sum of its four edge variables at most
three.

For a proposed incident direction set `T` at `v`, its replacement is legal
exactly when each `W(v+e_i+e_j;i,j)=0` for `i,j∈T`. These are precisely the
two opposite edges which would complete the square with the proposed pair.

## Exact energy change

Let `d=d(v)`, `t=|T|`, and put

\[
C_v=\sum_{i<j}W(v;i,j),\qquad
P_v=\sum_i\sum_{j\ne i}W(v+e_i;\min(i,j),\max(i,j)).
\]

The sum `P_v` counts two-edge paths starting at `v`. If
`r_i=d(v+e_i)−E(v,i)` is the fixed outside degree of the neighbor, the exact
change in squared-degree energy is

\[
\Delta S=t^2+t+2\sum_{i\in T}r_i-2d-2C_v-2P_v.
\]

This follows from `d²=d+2C_v` and
`Σ_(i incident at v)(2r_i+1)=d+2P_v`. The edge-count change is `t−d`.

Changing a star changes one center degree by at most `n` and each of its
`n` neighbors by at most one, so `|ΔS|<3n²`. Thus for
`M=4n²+1`, the inequality

\[
M(t-d)\le\Delta S
\]

for every legal `T` is exactly the required lexicographic local optimality:
an edge increase is impossible, equal edge count cannot lower energy, and
edge-decreasing moves automatically satisfy the inequality.

For illegal `T`, add
`B Σ_(i<j in T) W(v+e_i+e_j;i,j)` to the right side, with
`B=Mn+4n²`. This makes the constraint automatic whenever a conflicting
pair is present. All coefficients and all accepted witnesses are integral.

## Defect and symmetry reduction

The degree identity gives the linear expression

\[
D=\sum_{v,i<j}W(v;i,j)-(n-1)e+\binom n2 2^{n-2}.
\]

The model requires `D≥1` and more than half the ambient edges. Positive
defect implies at least one empty square, so translation and coordinate
permutation may place that square at the origin in directions zero and one.
The model fixes those four edges absent.

## Actual runs and their limited conclusion

| Dimension | Binary variables | Constraints | Budget | Outcome |
| ---: | ---: | ---: | ---: | --- |
| 5 | 400 | 2,070 | 45 seconds | Time limit; no feasible solution |
| 6 | 1,152 | 7,222 | 60 seconds | Time limit; no feasible solution |

The exact solver messages are in `minvar-milp-q5-receipt.json` and
`minvar-milp-q6-receipt.json`. Neither run produced an infeasibility
certificate, and neither supplies a mathematical exclusion. Any future
positive witness must be checked independently; the solver is used only
for discovery. The desired unrestricted asymptotic estimate remains open.
