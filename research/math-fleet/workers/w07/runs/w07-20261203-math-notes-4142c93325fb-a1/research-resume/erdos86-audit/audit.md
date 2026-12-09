# Square-free cube audit

This note audits the supplied six-dimensional example and its parity lifts. It proves that a two-direction edge-count optimum can have positive defect. The six-dimensional example admits a two-direction edge-preserving defect reduction. A separately discovered and independently verified seven-dimensional example has a unique maximum completion in every pair of coordinates and positive defect. These examples do not resolve the asymptotic extremal problem.

## Square identity

Let `s_e = 2·1[e retained] − 1`. At a vertex the sum of incident signs equals `2d(v) − n`. On expanding the squares and summing, diagonal terms contribute `n 2^n`. On each square the sum of the four corner products is `(s_top+s_bottom)(s_left+s_right)`. This equals 4 for an empty or full square, −4 for two opposite edges, and zero otherwise. The off-diagonal terms occur with coefficient 2. For every subgraph, therefore,

`sum_v (2d(v)−n)^2 = n 2^n + 8(S0 + S4 − S2opp)`.

For a square-free subgraph write `D=S0−S2opp`. If its density is `p=e/(n 2^(n−1))`, Cauchy–Schwarz gives `(2p−1)^2 ≤ 1/n + 8D/(n² 2^n)`. It suffices to find one global edge optimizer in each dimension with `D=o(n² 2^n)`.

## Base verification

`verify.py` independently decodes the masks and certifies 126 edges, per-coordinate counts 21, 21, 22, 22, 18, 22, degree multiplicities `3:21, 4:28, 5:13, 6:2`, and faces `empty:1, single:36, adjacent pair:15, triple:188`. All other face counts vanish. The exact field sum is 392.

For a fixed direction `i`, identify candidate edges with their lower vertices in `Q5`. Join two neighboring candidates if both transverse edges closing their square are present. Feasible selections are independent sets of this bipartite graph. Let `I` be the given selection. For every `z∈I` the verifier matches all rejected candidates to distinct neighbors in `I−{z}`. Thus every nonempty set of rejected candidates has strictly more neighbors in `I` than its own size. Adding any rejected candidates costs more selected neighbors than it gains, so `I` is the unique maximum.

The vertex order `HAMILTON` in the script is an explicit certified Hamilton cycle. Any independent set of 32 vertices on that cycle must alternate. Thus the two cube parity classes are exactly the maximum independent sets of the base graph. The original recovered verifier instead establishes that every retained edge belongs to a perfect matching in a connected graph. Both arguments give the same independent-set conclusion.

## Parity lift

Repeat the base on each layer of `j` fresh bits. At lower endpoint `v` in a fresh direction `k`, retain the edge iff the sum of all bits other than `k` is even. An old/old face repeats the base face. On an old/new face exactly one new side is present and the old sides agree, leaving one or three edges. On a new/new face there is one edge of each direction, forming an adjacent pair. Thus `D=2^j`, and the edge count is `(126+16j)2^j`. With `n=6+j`, the density is `1/2+15/(16n)`.

For an old mutable direction the completion graph splits into `2^j` old conflict graphs, so uniqueness persists there. For a new mutable direction it splits into `2^(j−1)` copies of the base graph, indexed by the other new bits. Each copy has exactly two maximum choices. Thus a new coordinate has `2^(2^(j−1))` maximum completions. Their defects tie as well. Holding a candidate out, the two endpoint degrees sum to `2d_base(v)+(j−1)` because the other new edges are complementary across the mutable direction. Adding the edge changes the field sum by `16d_base(v)−48`. Both base parity classes have 32 vertices and the same base degree sum 126.

## All pairs of mutable coordinates at the base

`verify_pairs.py` exhausts exactly all completions containing at least the original number of edges. For a fixed pair `(i,k)`, first drop its internal square constraints. There are four independent conflict graphs on 16 vertices, one for each mutable direction and each value of the other mutable bit. For all `2^8` choices of their left-side independent subset, the allowed right-side vertices are determined. The sum of the four independent-set maxima exceeds the original mutable-edge count by at most one. Enumerating every selection at most that slack below its component maximum and reinserting the 16 internal-square constraints is exhaustive.

No pair can increase the edge count. Thirteen pairs have just the given maximum. Pairs `(0,1)` and `(2,4)` each have two maxima, one of defect one and one of defect zero. Using labels `(direction, lower vertex)`, the two alternatives are

| Pair | Remove | Add |
| --- | --- | --- |
| `(0,1)` | `(0,12), (1,5), (1,45)` | `(0,4), (0,44), (1,13)` |
| `(2,4)` | `(2,1), (2,41), (4,13)` | `(2,9), (4,5), (4,45)` |

Repeating either replacement in all old layers of a parity lift drops its defect to zero while keeping all its edges in count.

The nonextremality holds independently of these equal-cardinality replacements. In `Q4` delete the eight edges `(0,0), (0,14), (1,5), (1,8), (2,2), (2,9), (3,3), (3,4)`. They form a perfect matching, and lower endpoints of the two deleted edges in each direction have Hamming distance three. No square contains two deleted edges. The eight edges cover `8·3=24` distinct squares, which are all the squares. The remaining 24 edges form a square-free subgraph. Its parity lift to dimension `6+j` has `(128+16j)2^j` edges, beating the supplied lift by `2^(j+1)`.

## Exact replacements applicable in every dimension

Let `d_ij` be the defect from faces in directions `i,j` and let `r_i=Σ_{j≠i} d_ij`. For a graph lexicographically maximizing `(e,−D)` over every pair of mutable directions, every direction holds at least `2^(n−2)` edges. A parity class of the other bits always supplies that many without conflict. Call a direction balanced when it has exactly that count.

* A balanced direction `i` can be replaced by the edges for which the parity of all other bits is zero. Every square through `i` then contains exactly one `i` edge, so its defect is zero. Hence `r_i≤0`.
* For balanced directions `i,j`, set `P` to the parity of the other `n−2` bits. Put in both `i` sides of each local square if `P=0`, and both `j` sides if `P=1`. This is always feasible. All affected squares through outside directions have exactly one mutable side, while each `(i,j)` square has two opposite edges. Consequently `r_i+r_j−d_ij ≤ −2^(n−2)`. If all coordinates are balanced, summation yields `(2n−3)D≤−binom(n,2)2^(n−2)`.
* For a parity lift and two new mutable coordinates, the same replacement drops defect by exactly `2^(n−2)` while preserving the edge count. A naive parity lift with at least two fresh bits therefore never preserves two-direction lexicographic optimality.

These replacements lose cardinality when applied to surplus directions, a genuine obstruction to a universal local argument. For a global maximum write `p_n=e_max/(n2^(n−1))` and `q_i=m_i/2^(n−1)`. Each of the two layers perpendicular to `i` has at most `e_max(n−1)` edges. Therefore `q_i ≥ n p_n−(n−1)p_(n−1)`. The densities `p_n` decrease by averaging subcubes. On an infinite subsequence `n(p_(n−1)−p_n)→0`, by summability and divergence of the harmonic series. If the limiting density exceeds one half, all directions have normalized edge count at least that limiting density minus `o(1)` on this subsequence. In particular all have genuine surplus, so the balanced-coordinate inequalities alone cannot rule out the counterfactual.

## General pair completion objective

Index a mutable `(i,j)` face by its remaining bits `z`. At its corner `(t,s)`, let `u_ts` be the frozen incident degree. Let `a_s` mark the `i` edge at `j=s` and `b_t` the `j` edge at `i=t`. Each of the four layers of choices must be independent in its conflict graph with frozen directions. At each `z` also require `a_0+a_1+b_0+b_1≤3`. These conditions are necessary and sufficient for global square-freeness with this pair mutable. At fixed edge count, minimizing `D` is equivalent to minimizing the sum of squared degrees. The contribution of this face above its frozen contribution is

`Σ_s [2(u_0s+u_1s)+2]a_s + Σ_t [2(u_t0+u_t1)+2]b_t + 2(a_0+a_1)(b_0+b_1)`.

The final nonnegative product couples the two mutable directions. Choosing maximum independent sets for their four layers separately can violate the internal face constraint even in the supplied graph, where the relaxed optimum exceeds the valid one for seven of the 15 pairs. No bound on defect in genuinely surplus pairs follows here. The weaker asymptotic two-direction smoothing bounds and the full cube conjecture remain unproved. The seven-dimensional witness below rules out the exact proposed sign bound.

## Forced choices in surplus directions

There is also a first-order inequality available without an equal-cardinality parity replacement. For a direction `i`, order its bipartite conflict graph by the cube parity classes `L0,R0`. The maximum independent sets have the form `L ∪ (R0−N(L))`, where `L⊆L0` maximizes `|L|−|N(L)|`. This expression is supermodular, so its maximizers are closed under intersections and unions. Taking the intersection and the union of all maximizing left sets gives two canonical maximum independent sets. At every candidate, the average of their two signs is `F_i(v)`, equal to +1 if the candidate appears in all maximum completions, −1 if it appears in none, and 0 if it is flexible. The equality for right-hand vertices follows by inclusion-reversal of neighborhoods.

At a lower endpoint `v`, set `t_i(v)=d^−(v)+d^−(v⊕2^i)−(n−1)`, where `d^−` omits direction `i`. Write `x_i(v)=2·1[(v,i) retained]−1`. Summing the four corner products in every incident face gives `2r_i=Σ_v x_i(v)t_i(v)`. At fixed cardinality the one-direction degree-squared objective is affine in this same sum. A lex-optimal choice therefore satisfies

`2r_i ≤ Σ_v F_i(v)t_i(v)`, and `4D ≤ Σ_i Σ_v F_i(v)t_i(v)`.

Moreover, `Σ_v F_i(v)=2m_i−2^(n−1)` because the two extreme completions have equal size. Thus all cardinality surplus survives on forced choices. A bound on their degree-weighted correlation could control defect, but no such bound has been established. In the supplied base every choice is forced and the directional inequality is an equality, illustrating the precise limitation of the one-direction averaging.

## Independently verified seven-dimensional obstruction

A separate search generated the seven masks `b67bebe17ebeb16b, e31dbebb27d7e73d, 9edb7977eb6b7bd6, f7f6673cd764edfb, e51b69cdda9627ce, 98f7ebdef93cfb9b, b669799669969669`, with the same bit-order convention as at dimension six. `verify_q7.py` checks them independently with the Python standard library, and `verify_q7_output.txt` records its complete output.

This graph has 286 edges, distributed `42,42,44,44,36,44,34` by direction. The face census is 2 empty, 98 singles, 98 adjacent pairs, 474 triples, zero opposite pairs, and zero full faces. Thus `D=2`. In each of all 21 pairs, the relaxed independent-set bound exceeds the given mutable edge count by 0, 1, or 2. All `2^16` choices on one parity side of each 32-vertex component are evaluated. Every permitted other-side subset within that slack is then enumerated and all four row choices are combined subject to the original cardinality cutoff and the exact mutable-square constraint. In every pair only one valid completion reaches 286 edges. The graph itself reaches that count, so it is the unique completion. The local optimum is strict in edge count and thus lexicographically optimum for any secondary statistic.

This refutes the statement that every square-free graph maximizing `(e,−D)` over every pair of mutable directions satisfies `D≤0`. The `Q4` construction above supplies 288 edges in `Q7`, certifying the example is not globally extremal. A finite defect of 2 leaves both an `O(n2^n)` bound and an `o(n²2^n)` bound unresolved.

## A stronger global switch tested against the seven-cube

Fix one parity of cube vertices and choose a set `T` on that side. Toggle all `n` incident edges at every vertex of `T`. The stars are edge-disjoint, so the edge-count change is `Σ_(v∈T) (n−2d(v))`. On each square, the two corners of the chosen parity partition its edges into two pairs. A mixed pair remains mixed after toggling. Consequently only an empty square or a square with two adjacent edges centered on the chosen parity imposes a restriction. The two diagonal vertices of an empty square cannot both be toggled. For a two-adjacent-edge square with a full corner and an empty corner on the chosen side, toggling the empty corner requires toggling the full corner. These prohibitions and implications are both necessary and sufficient for square-freeness. A global edge maximizer forbids every feasible switch with positive edge gain, and a global lexicographic maximizer also forbids a zero-gain switch reducing defect.

On the strict pair-optimal seven-cube, toggling full stars at vertices `{23,95}` produces 286 edges and defect −2. Toggling `{38,70}` produces the same counts. Each switch acts on a pair of vertices at distance two, of degrees 4 and 3. The new face census in either case is 2 empty, 98 singles, 94 adjacent pairs, 4 opposite pairs, 474 triples, zero full. Thus a move ignored by the direction-pair obstruction lowers the secondary objective, and the difference has a direct four-face interpretation. The exact flow calculation in `verify_star_switch.py` additionally shows that neither parity admits a cardinality-increasing full-star switch. These are the only nonempty equal-cardinality feasible switches on their respective parities. This does not imply a global defect sign bound.

An even smaller feasible change uses only edges of one vertex star. At vertex 4, switch the three retained directions `{1,3,5}` to `{0,4,6}`. Its exact face census becomes 1 empty, 98 singles, 99 adjacent pairs, 2 opposite pairs, and 472 triples. It has 286 edges, no four-edge face, and `D=−1`. For any vertex `v`, put a conflict edge between directions `i,j` when both outer edges from its two neighbors to `v⊕2^i⊕2^j` are present. A star replacement is precisely an independent set in this graph. At fixed cardinality, minimizing its global defect means minimizing the sum of `d(v⊕2^i)−1[(v,i) originally retained]` over the chosen directions, since all other altered degrees are distinct neighbor endpoints. A global lex maximizer has to attain this minimum. `verify_vertex_stars.py` exhausts all single-star choices at all 128 vertices. None gains an edge, but 18 admit an equal-size replacement lowering defect. The best defect decreases are 1 at ten vertices, 2 at six vertices, and 3 at two vertices. Thus even the combination of strict direction-pair edge optimality and all individual stars being edge optimal fails to imply the sign bound. Adding star-wise secondary optimization excludes this particular witness.

For the summed star inequality put `X(v)=2d(v)−n` and let `x_i(v)` be the sign of the edge in direction `i` at `v`. Choose any probability mixture of maximum independent sets in the star conflict graph at `v`, writing `a_(v,i)` for its expected edge signs. At a star-lex optimum the original choice minimizes the linear form with fixed coefficients `X(v⊕2^i)−x_i(v)` among all such choices. Summing over vertices yields

`8D ≤ Σ_(v,i) a_(v,i) [X(v⊕2^i)−x_i(v)]`.

Indeed the same sum with `a_(v,i)=x_i(v)` equals `Σ_v X(v)^2−n2^n`, since an edge has the same sign at either endpoint. This inequality controls only what can be changed while the center degrees are held fixed at maximum cardinality. Every admissible mixture has `Σ_i a_(v,i)=X(v)`. If `X=μ+f` with `μ` its mean, the neighbor term contains the invariant contribution `μ²2^n`. For a regular square-free subgraph already maximizing each star cardinality, the secondary optimization holds automatically. Replacing `k` retained star edges by `k` other edges creates `k` neighbors of degree `r−1` and `k` of degree `r+1`, at total squared-degree cost `2k`. Any regular graph minimizes the global squared degree at its edge count as well. Bounding defect solely by a generic equal-cardinality degree-balancing principle misses the possibility of a regular graph with high edge count. Ruling out such a graph requires using the square-free and cardinality structure. No existence of a dense regular counterexample is claimed.
