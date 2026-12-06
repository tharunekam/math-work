# Optimal repairs of four-part blowups

Let a uniform three-graph on four colors be blown up to color classes of sizes $n_0,n_1,n_2,n_3$. A repair is a uniform three-graph in which no four vertices span exactly one or four edges. Cost counts unordered triples whose membership changes.

If a class is missing, the blowup is already clean. The same holds for a base with zero, two or three edges. In each case the original graph is the unique minimum-cost repair.

Suppose all four classes are occupied and the base has one or four edges. Set $N=\prod_i n_i$ and $M=\max_i n_i$. The minimum cost is $N/M$. The complete set of optimal targets consists of toggling one whole face type opposite a class of size $M$. Thus its cardinality is the number of largest classes.

To see why a repair attaining this cost must have this form, count the $N$ transversals that choose one vertex from each class. Every transversal originally induces the bad base, so every transversal contains a changed triple. An edit on three distinct colors belongs to $n_i$ transversals when it omits color $i$. All other edits belong to zero. If $D$ is the set of edits, then
$$
N\leq \sum_{e\in D\text{ on three colors}} n_{i(e)}
 \leq M\,\#\{e\in D\text{ on three colors}\}\leq M|D|.
$$
At cost $N/M$, equality at every step forces every edit to use three colors, to omit a largest class, and to be the sole edit in each transversal containing it.

All repaired edges now use three distinct colors. Replace one vertex $x$ of a prospective triple $xyz$ by a distinct vertex $x'$ of the same color. If $y,z$ use two other colors, the only possible edges on these four vertices are $xyz$ and $x'yz$. Cleanliness forces both indicators to agree. Replacing each coordinate in turn shows that membership is constant on every three-color type. The repaired graph is therefore a blowup of a base graph. Its single edit on a transversal toggles one whole face type, and that type omits a largest class. Conversely every such toggle changes the base edge count from one to zero or two, or from four to three. Pulling this clean template back gives the required repair at cost $N/M$.

The complete optimizer check runs in `node verification/check_four_part_distance.js`. It compares all minimizing clean labeled graphs with the predicted set of toggles for every one of the 87,376 colorings and templates through order six. There are 93,136 input–optimum pairs. Multiple distinct optima occur for 5,520 inputs. The Lean statements in `W390FourPartOptimalTargets.lean` are research results awaiting native verification.
