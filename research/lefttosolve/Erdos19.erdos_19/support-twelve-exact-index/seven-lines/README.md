# Seven large lines on twelve supported points

Let $F$ be seven distinct sets of size 3, 4 or 5, supported on exactly twelve points. Suppose two different sets have at most one point in common and the sum of `choose(card,2)−1` over the seven sets is at most 23. Two lines meet if their intersection is nonempty. A hard arrangement is one whose intersection graph is not five-colorable.

**Theorem.** Every such arrangement has at least two disjoint pairs. Every hard arrangement has exactly one line whose deletion leaves six mutually meeting lines. That line has a private point. Up to point relabeling, exactly three hard arrangements have only two disjoint pairs. Each has six-colorable large lines and a fivefold pencil.

## The disjoint-pair bound

Write $q$ and $p$ for the number of quads and quintuples. Their excess costs over triples are 3 and 7. Consequently $3q+7p\le 9$, total incidence $T=21+q+2p\le24$, and the number of repeated incidences $D=T-12\le12$.

Let $m_x$ be the pencil size at a supported point. If every $m_x\le3$, linearity counts each meeting line pair once. Its count $I$ satisfies $2I=\sum_x m_x(m_x-1)\le3\sum_x(m_x-1)=3D\le36$. As there are 21 unordered pairs, at least three are missing.

Now take a pencil of size $m\ge4$. Its lines meet each other only at the hub. Each contributes at least two private-to-the-pencil tips. Thus $1+2m\le12$ and $m\le5$. For each of the $7-m$ outside lines, the intersections it makes with pencil lines occur on distinct pencil tips. If $s$ is the number of missing pencil-to-outside incidences, counting first the common hub and then those actual crossings gives

$$D\ge (m-1)+m(7-m)-s.$$

This is the partial-crossing version of the W633 pencil argument. Each outside line may additionally meet earlier lines away from the pencil, which can only increase $D$. For $m=4$ this gives $s\ge3$. For $m=5$ it gives $s\ge2$.

## A unique deletion

The disjointness graph of seven hard lines has neither a two-edge matching nor a triangle. In the first case two disjoint pairs can each share a color, and in the second case all three mutually disjoint lines can share a color. Both give five colors. An intersection pair of disjointness-graph edges must have one common endpoint. Any further edge avoiding that endpoint would create a two-edge matching or the triangle. Hence every disjoint pair shares one line. There are at least two different disjoint pairs, which makes that line unique.

Suppose the six remaining mutually meeting lines still span all twelve points. Their cost allows total incidences at most 21. The six-line pencil count shows that the only spanning model is a fivefold pencil with one quad, four triples and a five-point transversal. For completeness, a sixfold hub needs thirteen points; maximum pencil size two gives fifteen distinct repeated sites; pencil size three or four gives at least eleven repetitions, while at most nine are available. Five pencil lines then use at least nine repetitions including five distinct transversal crossings. Equality gives total incidence 21. The transversal must have size five and the pencil thus has four triples and one quad. These six lines already cost $4\cdot2+5+9=22$, leaving less than the cost of a seventh triple. Consequently the unique deleted line exposes at least one private point.

## Exactly two disjoint pairs

In the equality case $m=5$, $s=2$, $D=12$, and $T=24$. The size budget forces exactly three quads and four triples. Each of the two outside lines meets at most four pencil lines. The eight required crossings force both outside lines to be quads and force every one of their points onto a pencil line. Each misses exactly one pencil line. The two missing pairs meet in the disjointness graph, so they omit the same pencil line. The outside lines meet once, on one of the remaining four pencil lines. On the three others they use different tips.

There is one quad among the five pencil lines. It either is the omitted line, carries the common crossing point, or is among the three where the outside lines have different tips. Within each role, relabel the five pencil lines and then relabel the tips independently on each to identify any two arrangements. The fivefold hub is unique, since each other point lies on at most one pencil line and two outside lines. Its pencil quad and its role are therefore isomorphism invariants.

Explicit models use hub 0 and successive tip sets `12, 34, 56, 78, 9·10·11`. Index the five pencil lines from zero, and use $(o,h)\in\{(4,0),(0,4),(0,1)\}$, where the two outside lines omit pencil line $o$ and share their first tip on pencil line $h$. On each of the three other lines one outside line takes the first tip, the other its second. These models satisfy the hypotheses and are hard since deleting the omitted pencil line leaves a six-clique. Six colors suffice for all seven by merging one disjoint pair.

The companion program tests the complete archived 48-model layer and verifies each extremizer against these coordinates by minimizing the sorted multiset of point columns over all $7!$ row permutations. Across the 48 models, the number with 2, 3, 4, 5 and 6 disjoint pairs is respectively 3, 14, 14, 10 and 7. The mathematical classification above uses no census completeness assumption.

The W633 pencil-count argument and W18 six-clique deletion argument are used with attribution. The present refinement bounds all missing crossings and distinguishes the three sharp equality configurations.

## Independent exact partition count

Label the six lines left by the unique deletion. Points on at least two of them partition the fifteen edges of the complete graph on their labels into cliques, because every pair meets exactly once. The least-uncovered-edge search in `seven-twelve-partition.py` generates every such partition. Complete the six lines with private points, then choose which point types also meet the seventh line. A chosen set of types has disjoint six-line labels, by linearity. All remaining support slots belong to the seventh line, and one final zero column supplies the unsupported thirteenth point. Sorting these thirteen incidence columns quotients by point relabeling. Unlike the full-support program, the standalone twelve-point search tests every number of private points on the seventh line, including zero. None of the 14,130 labeled forms it produced has zero.

The program examined 332 partial six-clique partitions and 1,866 feasible private multiplicity patterns. It assigned each generated labeled form to exactly one of the 48 isomorphism classes, and every class occurred; the sorted normalized form stream has SHA-256 `2286168907e67bff6884b7e0a6e6fcdd5328494f58c19434539f532492e67b5e`. This rechecks the earlier W632 support-twelve census using the W633 full-support implementation. The six eight-row Lean certificates bind the 48 model rows to a total of 2,660 block/color assignments, using W18's sound `E19Packed.Fast.all_good` checker. Every completed family needs at least twelve colors because its twelve double lines through the unsupported point meet there pairwise.

## Counts for labeled vertices

With one distinguished hole, the 48 models represent exactly 3,408,063,120 labeled families. If the hole can be any of thirteen named points, the total is 44,304,820,560. For each of the 14,130 normalized point-column lists, labeling the twelve supported vertices gives $12!/\prod_s n_s!$ assignments, where $n_s$ counts the columns of type $s$. The hard system determines the omitted seventh line uniquely, so each labeled family is obtained for all and only the $6!$ orderings of its six-clique. Summing and dividing by $6!$ therefore gives the counts directly. A second calculation derives each orbit size from the order of its row stabilizer and the symmetric groups of equal column types. The three sharp models have point automorphism groups of orders 72 (omitted pencil quad), 48 (carrier pencil quad), and 8 (other pencil quad). The two programs agree for every orbit.

W18's earlier `E19Packed.sixSeven_checked` also contains exactly these 48 seven-line lists, literally preserving the line order within each. The independent census orders them differently. The complete permutation and formal list equality are in `E19SevenExisting.lean`. The supplemental six-shard bank checks alternative twelve-color witnesses on the same underlying families.

## Reproduction

Run `python seven-twelve-partition.py` to regenerate the ordered-form digest, per-class counts and labelled totals. Run `python seven-sharp-misses.py` to identify the three equality cases. `python compare-color-banks.py` reads the original W18 Lean literal from this repository, reconstructs the point masks and verifies every assignment in both color banks. It also recomputes all 48 point stabilizers independently of the partition search. These scripts use the Python standard library.

The original Lean 4.33.1 kernel checked both certificate banks, the exact permutation of the older bank, and `E19SevenExisting.certified_family`. The last theorem gives an actual function to `Fin 12` that distinguishes distinct intersecting masks for every listed model. `E19SupportCapacity.geometry_plan_coverage` proves completeness of the extension for any valid six-line incidence plan on a supplied support, and at thirteen points its planner is definitionally W633’s original. Run `bash replay-lean.sh` with Lean 4.33.1. All ten new module source digests and original axiom reports are in `native-lean.json`.
