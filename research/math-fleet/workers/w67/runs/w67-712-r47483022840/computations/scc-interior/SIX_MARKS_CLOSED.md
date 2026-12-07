# The three-by-six generic marked configuration is excluded

There is no finite positive support-minimal stationary counterexample to the coefficient-eight, threshold-one square-cover inequality with three generic marks on one side and six on the other. In fact every such counterexample must have at least four generic marks on each side. These conclusions concern the stationary reduction of the unrestricted block inequality.

Write A for the mass of the three-mark side and B for its opposite. THREE_MARK_18_5.md gives A>18/5. Every positive B row has its own nonempty subset of the three marked A predecessors, and a strictly excessive B row is needed. Thus all seven signatures occur, six marked and one unmarked. Coordinate permutations reduce the latter to a tripleton, a doubleton or a singleton.

Apply SIX_MARK_COARSE_REGION.md. Its native analytic rectangle proof gives B>17/10, Z>2/5 and Z_A/Z<5/8. On this entire domain the three conservative real-weight cube decisions below exclude A>63/16. For eligible completions the exact two-price singleton-star accounting is proved in SINGLETON_STAR_PRICES.md, using the vertex and same-part Gram bounds and a largest A singleton owner. The test refines closed real intervals, charges all selected core faces to their marginals, and rejects a box only at a proved inequality or cover obstruction. An unresolved unit-width box aborts the verifier.

With A≤63/16, apply the actual closed rectangular domain of FIVE_MARK_REGION.md. Its scalar proof needs A≥18/5, A≤63/16, B≤2, at most seven B vertices, total marked A weight at most two, and the small-side resource floor of THREE_MARK_18_5.md. Each holds in the six-mark model; THREE_MARK_TOTAL.md in fact gives a marked A weight at most 3/2. None of the analytic rectangle terms counts exactly five B marks. The needed lower bound is B>117/100, directly from B>1+1/[2(63/16−1)]=55/47>117/100. The published closed certificate gives B>19/10, Z>23/50 and Z_A<Z/2. On this finer domain all three cube decisions exclude A>18/5. This contradicts the original strict mass floor.

| Unmarked B signature | Nodes proving A≤63/16 | Nodes excluding A>18/5 |
| --- | ---: | ---: |
| Tripleton | 47,799 | 114,653 |
| Doubleton | 235,615 | 620,053 |
| Singleton | 844,243 | 722,957 |

The six trees together contain 2,585,320 nodes and 1,292,663 excluded leaves, with maximum depth 46. Three roots were replayed directly. For the three larger calls, all 32 first-five-decision prefixes were replayed separately. The aggregation counts every shared internal node and early terminal exactly once. Run `node verify_six_marks_closed.mjs` with the five accompanying files to check all six exact decisions.

SIX_ACTIVE_TERMINAL.md proves that each side has at least three generic marks and excludes three opposite three. A three-mark side dominates its opposite with total marked outgoing capacity at most three. If the opposite has seven marks then it occupies all possible signatures and contains no strictly excessive row. All strict excess would belong to the three-mark side, contradicting ONE_SIDE_EXCESS_THREE.md. Larger opposite mark counts cannot occur. THREE_FOUR_MARKS.md and THREE_FIVE_CLOSED.md exclude four and five opposite marks, and the present proof excludes six. Thus at least four generic marks in each part are necessary. The unrestricted coefficient-eight block inequality and the registered density theorem remain open.
