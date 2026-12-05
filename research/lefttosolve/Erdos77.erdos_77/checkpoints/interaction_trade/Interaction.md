# A common rank-one interaction for the Paley17 residual

One strictly positive integer cost profile isolates the unique blue-avoiding minimal red hitter in all four archived cases. With the archive's row indices `(2,0,10)` and column indices `(4,5,10,2)`, use

\[
w_{ij}=u_i+v_j+f_i g_j,\qquad
u=(1,1,23),\ v=(1,8,46,1),\ f=(4,2,1),\ g=(7,1,1,23).
\]

| Row index | Column 4 | Column 5 | Column 10 | Column 2 |
|---|---:|---:|---:|---:|
| 2 | 30 | 13 | 51 | 94 |
| 0 | 16 | 11 | 49 | 48 |
| 10 | 31 | 32 | 70 | 47 |

| System | Orientation | All hitters | Unique minimizer, encoded as `11i+j` | Cost | Next cost across all hitters |
|---|---:|---:|---|---:|---:|
| Raw | 0 | 1080 | 2, 26, 32, 115 | 161 | 162 |
| Raw | 1 | 540 | 4, 10, 24, 27, 112, 114 | 250 | 251 |
| Core | 0 | 135 | 2, 26, 32, 115 | 161 | 162 |
| Core | 1 | 81 | 10, 24, 27, 112, 114 | 234 | 235 |

For each orientation, a hitter meets every rectangle in the designated color. It is good when it contains no rectangle of the opposite color. Every case has one good minimal hitter and fifteen bad minimal hitters. The same costs work without refitting across these four tests. The archive's endpoint-additive obstruction gives a lower bound of one interaction in each test when pair costs are restricted to positive endpoint-additive profiles plus interactions. An LP search for fixed integer row factors located the candidate, and the independent exact-integer replay uses no solver.

Run `python check.py path/to/endpoint_weight_trade_test.json`. The default locates the archived JSON relative to this directory. The checker reconstructs the two Paley copies and the retained identification, generates the raw rectangles and peeled core, compares them to the archive, and scores every one of the 4096 raw and 512 core subsets in each orientation. `result.json` includes the source archive digest and all bad-minimal cost histograms. The graph is the archived maximum-order (4,4)-avoider. The twelve-pair residual is a restriction of its replacement interface.

## A sufficient condition for isolating a given hitter

For a finite interface, let an inclusion-minimal red hitter H have m pairs. Suppose columns can be given integer positions j so every nonempty row trace of H consists of all available columns at either a single position a or at two consecutive positions a and a+1. For a singleton row set q_i(j)=(j−a)². For a two-position row set q_i(j)=(j−a)(j−a−1). For an empty trace use q_i(j)=j²+1. All values are nonnegative integers. They vanish exactly on H. Each q has the common quadratic term j², a row constant, and a row-dependent multiple of j, so only one bilinear interaction is needed. Taking positions nonnegative ensures the constant terms in this construction are nonnegative as well.

Use positive costs 2+(2m+1)q_i(j), absorbing the two units in strictly positive row and column offsets. Any distinct red hitter contains a pair outside H by inclusion-minimality, so costs at least 2m+3 versus 2m for H. This construction permits signed interaction factors. The explicit common profile above satisfies the stronger condition of strictly positive factors and offsets. In the raw orientation 1 example the column order `(5,2,4,10)` makes the three good row traces consecutive pairs. For orientation 0, the two columns incident to old row 2 can share a position, with each remaining column receiving a separate position. The sufficient condition only depends on the target traces and cannot select the correct good hitter on its own.

## A graph-independent lower bound on interaction count

Consider opposite-linear, two-colored bipartite-interface rectangles, where every red and blue rectangle intersect in at most one pair. For every n≥2 there is a satisfiable abstract system, already inclusion-minimal within each color and stable under pure-variable peeling, for which isolating a good minimum in the designated orientation requires **at least n−2 interactions**. All clauses are singletons or 1-by-2 rectangles.

Use n rows and n original columns, with dᵢ=(i,i) and xᵢⱼ=(i,j) for j≠i. Add four columns providing distinct pairs yᵢ,zᵢ,tᵢ,sᵢ in each row. In row i put

* **Red** — {dᵢ,xᵢⱼ} for j≠i, {yᵢ,tᵢ}, and {zᵢ,sᵢ}.
* **Blue** — {dᵢ}, {xᵢⱼ,yᵢ} for j≠i, {yᵢ,sᵢ}, and {zᵢ,tᵢ}.

The clauses are distinct, each variable occurs in both colors, and the sole blue singleton in a row lies in no other blue clause. No red pair equals a blue pair. Thus the listed system survives both preprocessing stages and has opposite linearity. In a good hitter, the singleton forbids dᵢ, so all xᵢⱼ are present. This forces yᵢ absent, tᵢ present, zᵢ absent, and sᵢ present. The resulting H is a good inclusion-minimal hitter, with the forcing reasoning giving uniqueness. Replacing just row i's off-diagonal pairs by dᵢ gives a different inclusion-minimal red hitter. Both hitters keep the same guards. A positive cost profile that makes all minima good therefore has

\[
 w_{ii}>\sum_{j\ne i}w_{ij}\quad\text{for every }i.
\]

The n-by-n original cost matrix is invertible. Indeed, for a nonzero kernel vector choose a coordinate of maximum absolute value and apply that row's strict dominance. A cost matrix formed by row offsets, column offsets and r separable interactions is the sum of r+2 rank-at-most-one matrices. Hence n≤r+2. In particular a single interaction fails at n=4 even when the interaction factors may be signed and the endpoints are unrestricted, provided pair costs stay positive.

To obstruct *both* orientations, take a second disjoint copy on fresh endpoints and swap the colors in it. The union remains satisfiable, opposite-linear and unchanged by peeling. In either orientation there is a copy with the displayed constraint. Minimum hitters factor across components under additive pair costs. A bad minimizing component would make a bad global minimum, so the lower bound persists when the orientation may be chosen. `check_obstruction.py` independently enumerates every row assignment in the n=4 example and verifies these finite construction properties.

For comparison, on a full n-by-m interface, **min(n−1,m−1) signed interactions suffice** to reproduce every strictly positive target matrix along with positive offsets. Fix a reference row and take its column costs as a baseline. Use one row indicator per other row times its columnwise difference from that baseline. A sufficiently small positive common row offset can be subtracted from each baseline column to make both endpoint offsets positive. Transpose if m<n. On a partial interface extend the prescribed positive costs arbitrarily before factorization. In particular this realizes costs 1 on any inclusion-minimal H and |H|+1 elsewhere (when H is empty, positive unit costs suffice). This gives a near-matching worst-case bound for abstract rectangle systems, with the stated sign convention. These abstract examples have no established realization as actual Ramsey replacement interfaces, and they give no estimate for the diagonal Ramsey limit.

## Kernel verification

At commit `9039f19b7331975d97edef15cf0b3317997f72f1`, Lean 4.33.1 accepted all four concrete minimum theorems in `PaleyInteraction.lean`. In each orientation the exhibited witness hits every required rectangle, avoids every opposite rectangle, and has the displayed cost. The only nonnegative integer multiplicity vector that hits every required rectangle at or below that cost equals the exhibited witness. This includes all indicator vectors of hitting sets. The proof uses the small family of inclusion-minimal required clauses and linear integer arithmetic.

The same run checked five declarations about mixed differences, one finite penalty isolation lemma, and four guarded row-switch lemmas. All 14 new axiom audits passed. The archive contains the compiler commands, outputs and exact source digests. [Checker run](https://github.com/tharunekam/math-work/actions/runs/47491249883/job/145584259062)

The necessity of one interaction in the four displayed cases also holds when endpoint offsets are allowed arbitrary signs and the final pair costs must be positive. The two orientation-zero comparisons and the peeled orientation-one comparison have equal endpoint degrees. In raw orientation one, the cost of the good hitter minus that of its bad competitor is exactly the positive cost of pair 115.
