# A solver-free finite proof for the five-dimensional cube

**Theorem.** Let G be a spanning, square-free subgraph of Q₅. Suppose that replacing all edges incident to any one vertex can neither increase the edge count nor keep the edge count and decrease D. Here D is the number of empty squares minus the number of squares containing exactly two opposite edges. Then D ≤ 0.

The proof combines a counting argument with an exhaustive C++20 enumeration. Over the 16 corner representatives the program retained 42,223 star-optimal graphs with a distinguished empty square satisfying the local weight bound below. Their defects ranged from −14 through −2. These are labeled completions with a distinguished face, and the count depends on the symmetry convention. The program uses the standard library and requires no SAT solver.

## 1. What the historical SMT formula says

In a square-free graph, a square with e selected edges and a adjacent pairs of selected edges contributes 1−e+a to D. This gives 1 for an empty square, −1 for an opposite pair and 0 in the other cases. Every cube edge lies on n−1 squares. Every two edges meeting at a vertex determine a unique square. Thus, with m edges and vertex degrees d(v),

    D = binom(n,2) 2^(n−2) − (n−1)m + Σ_v binom(d(v),2).

Write S for the current directions at v. With its star deleted, let bᵢ be the degree of v⊕2ⁱ. A proposed direction set T is feasible exactly when it avoids selecting any pair i,j for which both cross edges (v⊕2ⁱ,j) and (v⊕2ʲ,i) are present. Only squares containing v can change. If |T|=|S|, the center and total-edge terms in the identity are constant, and the change is Σ_{i∈T}bᵢ−Σ_{i∈S}bᵢ. Star stability therefore maximizes cardinality and then minimizes this sum.

This is the condition implemented by the historical `search_star_smt.py`. Its first guarded condition for a k-set says that an admissible replacement requires |S|≥k. In the second guarded condition the list named `unspent` has n(n−1)−Σ_{i∈S}bᵢ true entries, and the list named `cost` has Σ_{i∈T}bᵢ. The joint threshold of n(n−1) therefore imposes the required weak inequality unless |S|≥k+1. Omitting the empty replacement loses nothing. Boolean edge names canonicalize the lower endpoint. The two conditions defining an opposite-only square require the parallel edges and negate both transverse edges.

In the `no_opposites=False` mode used by the finite Q₅ runs, the final defect test counts all empty-square indicators and all complements of opposite-square indicators. If there are F squares, their number of true entries equals F+D, so the threshold F+1 means D>0. The runs set no edge-count lower bound. A positive defect forces an empty square and a cube symmetry places it in the first two coordinate directions at the origin.

## 2. Why the historical case split covers the whole query

At any corner of an empty square, replacing the star by the two plane directions is feasible. A stable corner of Q₅ must therefore have two or three of its three exterior directions. Describe a deficient corner by the color of its single missing exterior direction, and leave a corner of degree three uncolored. The group acts by the eight square symmetries and arbitrary renaming of the three colors. Counting by the number of colored corners gives the following partition.

| Colored corners | Number of orbits | Reason |
|---:|---:|---|
| 0 | 1 | Only the uncolored square |
| 1 | 1 | Corners and colors are transitive |
| 2 | 4 | Adjacent or opposite corners, with equal or different colors |
| 3 | 4 | Three equal or three different give one each. With exactly two equal, the singleton lies next to or opposite the uncolored corner |
| 4 | 6 | Multiplicities 4, 3+1, 2+2 and 2+1+1 give 1, 1, 2 and 2. In the last two cases the equal pair is adjacent or opposite |

These 16 classes contain all 256 labeled patterns. The separate `check_logs.py` constructs the classes by reading the corners around the cycle and renaming colors in order of first appearance. It reconciles the exact reported representatives and multiplicities.

The all-uncolored case retains arbitrary permutations of the three exterior directions. Choose a neighboring parallel square with the fewest present edges and move its axis to exterior position 2. The remaining plane symmetries can arrange its edges without changing any neighboring plane's edge count. A proper subset of a square's edges has five types, with sizes 1, 4, 2, 4 and 4 for empty, singleton, opposite pair, adjacent pair and triple. The `finish_n5.py` lower bounds on the two other translated squares express exactly this minimum choice, including ties.

The logs contain 15 direct `unsat` statuses, an `unknown` for the unsplit sixteenth class and five `unsat` statuses covering that class. The historical logs report solver outcomes without proof objects. There is a minor limitation in the original account of its 48 pinned tests. The tests compared the conjunction of square-freeness and stability and disabled the defect requirement. The independent pin check scores candidate replacements by recounting the incident face types. Of those 48, 27 contain a full square, so the Python reference skipped their star inspection. Of the 21 square-free inputs, three were stable and 18 were unstable.

## 3. A weight bound for distinguished empty squares

In Qₙ, take an opposite-only square P and either of its two absent edges uv. If there are empty squares H containing uv, the other direction of H must be absent at both u and v. There are at most

    t(uv) = n−1−max(d(u),d(v))

choices. Give each such H weight 1/(2t(uv)) from P through uv. This rule is applied only when at least one H exists, in which case t(uv)≥1. Each edge of P distributes at most 1/2, so P distributes at most 1 in total. Consequently, if D>0, some empty square H receives strictly less than 1. All weights are invariant under cube symmetries.

At a corner of H in Q₅ the degree is 2 or 3. Measured in quarters, an opposite-only side square contributes 2 whenever either endpoint of its shared edge has degree 3, and 1 otherwise. There are exactly 12 possible side squares, four for each exterior direction. For each, the original edge is absent. Its other parallel edge is the corresponding edge of the neighboring translated square. The side square contributes precisely when this translated edge is absent and both exterior edges of the side square are present. The four corners' masks and three neighboring squares determine the entire weight. We may exhaust only those patterns of total integer weight at most 3.

As a special case, if all corners of H have degree n−2, then every exterior edge leaving H is present. For each of its n−2 exterior directions, the translated square must have an absent edge by square-freeness. The corresponding side square contributes 1/2, so H receives at least (n−2)/2. In Q₅ this already removes the all-outgoing sixteenth class from the independent proof.

## 4. Why the new enumeration is exhaustive

Identify Q₅ with Q₂ × Q₃. The Q₂ coordinate labels the four corners. The Q₃ coordinate is a three-bit exterior layer, at Hamming weight 0, 1, 2 or 3. The distinguished square occupies layer 000.

1. The program constructs all optimal star masks for every possible assignment of the twenty cross edges at the five neighbors of a center. They form a table with 2²⁰ entries. The score 32|T|−Σ_{i∈T}bᵢ orders feasible masks by cardinality and then minimum cost, since the total possible cost is at most 20. A second implementation checks *every table entry* by trying all 32 masks, testing pairs directly and comparing the cardinality and cost separately.
2. Fix the four corner masks at layer 000. On each of the three weight-1 layers, try the 15 proper edge patterns of its Q₂ square. A complete pattern would be a forbidden square. Apply the weight bound.
3. For each of the four corner labels, the three weight-1 vertices have six edges in total toward weight 2. Try all 64 assignments. The choices for different corner labels have disjoint edge sets. The star at its corresponding layer-000 vertex now has all twenty cross edges determined. Retain precisely assignments that pass its table lookup, then join the four choices.
4. At each corner label, each of the three weight-2 vertices has exactly three as-yet-free incident bits. These are its two in-plane edges and its one edge toward weight 3. Try all eight masks at each of the three vertices. Each weight-1 center sees precisely two of these weight-2 vertices, so three pair tables filter the 8³ possibilities by exact star optimality at the three weight-1 vertices. When combining the four corner labels require each repeated in-plane edge bit to agree at both endpoints.
5. At weight 3 the three exterior-direction edges at each vertex are now determined. Try the 15 proper edge patterns in its Q₂ square. Check the remaining weight-2 and weight-3 vertices. Every vertex now has an optimal feasible star. The program asserts endpoint agreement and rechecks all 32 stars. It counts D directly on all 80 squares, rejects a complete square by assertion and checks agreement with the degree identity.

Thus every graph relevant to a counterexample appears as a completion. Choosing representatives at the first step is optional. The `--all-corners` mode visits all 256 patterns and omits that reduction. The two runs used the same extension algorithm. The additional exhaustive table cross-check was executed in the representative run and its sanitizer build. Each of the 256 full-run rows matches its representative independently at every stage.

| Enumeration stage | 16 corner representatives | All 256 corner labelings |
|---|---:|---:|
| Corner / parallel-square choices receiving less than one unit | 16,165 | 255,228 |
| Assignments retained through stability at all four plane corners | 441,922 | 5,934,360 |
| Assignments allowing at least one row independently for every corner label | 33,314 | 416,460 |
| Edge-consistent assignments through the edges entering the last square | 63,394,549 | 780,975,240 |
| Complete feasible, star-optimal graphs | 42,223 | 515,520 |
| Positive-defect graphs | 0 | 0 |

Only five corner representatives gave complete graphs, with multiplicities 10, 1,494, 10, 697 and 40,012. Twelve retained graphs had D=−2. The latter bound applies to the distinguished low-weight family. For all star-optimal graphs the proved bound is D≤0.

## Reproduction and scope

From this directory, run the commands below with a C++20 compiler and Python 3. Leave assertions enabled.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror exhaust.cpp -o exhaust
./exhaust > reproduced-representatives.log
cmp reproduced-representatives.log verified-representatives.log
./exhaust --all-corners > reproduced-all.log
cmp reproduced-all.log all-corners.log
python3 check_logs.py --all-corners reproduced-all.log --original ../erdos86-star-challenge
```

The last option reads the original split logs and may be omitted when they are absent. The representative run takes roughly half a minute on the test machine. A second build with undefined-behavior sanitization produced the same representative log. The finite proof depends on the displayed counting argument, the enumerator, and ordinary compiler and execution correctness. A proof-assistant formalization remains open. The conclusion concerns Q₅ and single-star moves. The general extremal-density question remains open.
