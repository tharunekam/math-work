# Which rectangle patterns a Ramsey fixed side can realize

**The n-row guarded obstruction requires n<k under any endpoint-preserving realization in a replacement interface whose fixed copies avoid monochromatic Kₖ.** In particular its n=4 grid cannot occur in either color in a Paley17 (4,4) replacement interface. This excludes that specific encoding and its endpoint relabelings. It does not prove that rank-one weights suffice for every actual Ramsey interface.

## Column co-occurrence

For a family F of colored rectangles D×B on old rows E and new columns W, define a graph Hᶜ_W on W. Distinct x,y are adjacent when some rectangle of color c has x,y∈B. A realized rectangle comes from a candidate clique D∪B∪S with all prescribed edges of color c. The interface leaves the old–new pairs unprescribed. The edge between x,y∈B is already fixed in the new copy. Thus Hᶜ_W is a subgraph of the color-c graph on W. The proof applies to the old-row graph Hᶜ_E as well. The rectangle witnessing one column pair may differ from the rectangle witnessing another.

The two column co-occurrence graphs accordingly have disjoint edge sets. Each clique of Hᶜ_W injects into a fixed clique of the same color. When that fixed graph avoids Kₖ, every n-clique of Hᶜ_W has n<k, since otherwise the first k distinct vertices would give a forbidden clique. This conclusion uses neither maximality of the ambient Ramsey graph nor any hypotheses about weights.

In the archived generator `col(a,b)` returns `null` exactly on the enumerated old–new pairs. A candidate survives only when the set of colors on its remaining pairs has size one. That unique color is stored as `c`. The subsequent SAT constraint requires at least one missing pair to be colored differently, while the fixed new–new edges themselves retain `c`. The Paley implementation stores quadratic-residue differences as 1 and nonresidue differences as 0. Both color graphs avoid K₄. Restriction, removal of a same-color superset, and pure-variable peeling each discard whole rectangles. Thus the co-occurrence graph for every surviving subfamily is still a subgraph of the same fixed color graph. [Generator](https://github.com/tharunekam/math-work/blob/605579c4be76926ba08562ce9cc2ebfd9051ad78/research/lefttosolve/Erdos77.erdos_77/endpoint_weight_trade_test.js) · [Original interface definition](https://github.com/tharunekam/math-work/blob/605579c4be76926ba08562ce9cc2ebfd9051ad78/research/lefttosolve/Erdos77.erdos_77/InterfaceCore.md)

## The guarded family and the kind of isomorphism

For i≠j, the designated-color rectangle containing dᵢ=(i,i) and xᵢⱼ=(i,j) puts original columns i and j together. Its new-side projection forces their color-c edge. All pairs of the n original columns are covered in this way, so they form Kₙ regardless of the four guard columns. One global injective column relabeling carries that clique to a clique on n distinct new vertices. A global row–column interchange carries it to the old copy, which also avoids monochromatic Kₖ. The full guarded variable grid has connected bipartite endpoint-incidence graph K_{n,n+4}. Any incidence isomorphism preserves its unique bipartition up to one global swap. A global color swap interchanges two Kₖ-free color graphs. These relabelings preserve the obstruction. Having n<k only passes this necessary condition.

An arbitrary permutation of **pair variables** can change their endpoints and hence their co-occurrence graph and the class of additive-plus-bilinear costs. For an explicit n=4 example, independently permute the four original columns in each row so that dᵢ always occupies the same new column D, and the three xᵢⱼ occupy three leaf columns. Keep the guard columns Y,Z,T,S fixed. This bijects the variables and transports every clause and its color. The forced same-color original-column pairs now form a single star D–leaves. The additional same-color pairs are Y–T and Z–S. The opposite-color pairs are Y–leaves, Y–S and Z–T. The singleton at D imposes no new–new edge color.

All these column conditions admit actual labels drawn from the eleven archived Paley new-side vertices W. The following assignments use ordinary vertex labels rather than interface indices.

| Stored color c of the guarded red clauses | D | Leaves | Y | Z | T | S |
|---|---:|---|---:|---:|---:|---:|
| 0 | 2 | 8, 12, 13 | 4 | 11 | 9 | 5 |
| 1 | 4 | 8, 12, 13 | 2 | 5 | 11 | 9 |

The squared nonzero residues modulo 17 are 1,2,4,8,9,13,15,16. Comparing the listed differences with these eight residues verifies every required column edge. This explicitly shows how a hypergraph isomorphism that forgets endpoints can evade the column-clique test. It supplies no retained-vertex witness for any rectangle and makes no assertion that the re-encoded full family occurs in a Ramsey interface.

## Lean scope

`CliqueRealizability.lean` uses tagged old, new and retained vertices, an optional fixed edge color, and the two projections of a candidate vertex set. It proves that a forced co-occurrence edge has the fixed color, that the relation is monotone under subfamilies, and that complete pairwise co-occurrence on `Fin n` in a retained family forces `n < k` under the no-monochromatic-injection hypothesis. The `Fin k → Fin n` restriction is explicit. The tagged candidate condition retains only the prescribed-edge property needed for the projection argument. The specific guarded clauses supply the complete pairwise co-occurrence premise as shown above.
