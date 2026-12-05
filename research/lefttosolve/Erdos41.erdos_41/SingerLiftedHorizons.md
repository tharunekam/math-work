# Cubic horizons for integer lifts of complete projective-line charts

For q=2,3,5,7 use the projective degree-four line construction described in `SingerCubicTwenty.md`. Enumerate every line of the family through the identity (after excluding the degree-two line) and all units of the cyclic group of order v=q³+q²+q+1. Sort the full set C of q+1 representatives in [0,v). Keep every distinct full chart satisfying its one-based cubic deadlines. The benchmark prescribes this whole chart as the initial row and permits further positive integers only in residue classes belonging to C. Every partial row is tested for ordinary integer B₃ and the unit cubic deadlines.

| Field size q | Period v | Complete compatible charts | Maximum rank, for every chart | Nodes in the full ordinary search |
|---:|---:|---:|---:|---:|
| 7 | 400 | 25 | 9 | 213 |
| 5 | 156 | 32 | 8 | 1251 |
| 3 | 40 | 25 | 10 | 75974 |
| 2 | 15 | 10 | 13 | 10027914 |

Thus all ninety-two compatible full charts have a finite residue-preserving extension horizon, and its exact value is independent of the representative chart for each of these four field sizes. `verify_singer_lifted_horizons.mjs` constructs the charts and runs two independent traversals. The first incrementally maintains the ordinary one-, two- and three-sum sets. The second maintains twelve signed coefficient tables and traverses candidates in reverse order. They agree on every depth count for every chart. Each maximal example listed in the JSON also passed direct enumeration of all unordered three-term sums, with repetitions. In total the two traversals checked matching full frontiers with 10,105,352 nodes across the four field sizes. The twenty-term row in `SingerCubicTwenty.md` uses an unrestricted integer extension after its initial eight-point chart; its ninth value is 324, outside the permitted modular classes of that chart.

## Two structural explanations

For any partition into low and high colors inside a B₃ set, the set of all signed displacements high minus low is sum-free, even with repeated summands. If x−a+y−b=z−c with x,y,z high and a,b,c low, the triples [x,y,c] and [a,b,z] have equal sums. Their numbers of high entries are two and one, so they cannot be permutations. Also every cross-color displacement determines its unique ordered endpoints by B₂.

Apply this to the full chart below v and the appended elements above v. Each new element over a base representative a has the form a+kv with k≥1. The integer quotients k are distinct: equal positive displacements recover both endpoints. Their set contains no relation k+l=m, including the case k=l. The Lean source `CrossDifferenceSumFree.lean` gives the underlying colored B₃ statements and the three-quotient bound. Its kernel receipt is pending.

For q=7 the first two possible additional terms would have quotients at most one and two, since 9³<2v and 10³<3v. Distinctness forces quotients 1 and 2, contradicting 1+1=2. For q=5 the first three possible additional terms have quotient bounds 2,3,4 since 7³<3v, 8³<4v and 9³<5v. Any three distinct positive integers meeting these bounds contain a Schur triple. The signed computation supplies the upper bounds for q=2 and q=3, and the direct witnesses attain all four maximum ranks. These results concern the prescribed complete base and its own residue classes.
