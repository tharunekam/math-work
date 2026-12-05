# Three-center fixed triangulations with two simultaneous physical forests

Use the same actual two-Moore fillings, oriented terminal labels, and good-corridor condition as UNCOLLARED-TWO-CENTERS.md. Let p≥10, q>p, and 3q−py=δ∈{−1,+1}. Set r=q mod p and let dist(v,pℤ) be the least absolute distance to a multiple of p. Let b bound the number of bad corridor lifts. Suppose

- p−b≥7;
- b<dist(q,pℤ) and b<dist(2q,pℤ);
- b+1<r and b+8<p+δ.

Then the original fixed triangulation has a physical full-column top unit and an integral spanning two-tree. In particular b=0 always meets these inequalities when p≥10 and 3q≡±1 mod p. W01 supplies b≤L−2 at circle length L and good corridors under its graph-precompletion hypotheses for L≥4. Examples include p=11,q=15 with two bad corridors, p=16,q=21 with three bad corridors, and p=17,q=23 with four. No subdivision of the given filling is used.

## Finding a three-center seed whose normalized edges form a forest

Retain only good corridors. For any connected component of the resulting physical bipartite sector graph with h A sectors and k B sectors, |qh−pk|≤b, because every good edge within the component contributes equally on both sides. The original degrees are q,p and the difference between the two numbers of deleted incidences is bounded by b. All B retain an edge and no component has only one or two A sectors under the distance assumptions.

If a B sees three different A sectors, its three good edges give a physical star. They use three distinct negative tiles, so the three normalized interface edges form a forest. Otherwise each B sees either one A or two. Call the latter a split B. Each split B has at least seven edges after deletions, hence its larger sector group has at least four. Within any single fixed pair (A,B), all corridor occurrences have distinct positive tile labels and distinct negative tile labels. Therefore their normalized interfaces form a matching.

In each physical component create the projected graph on A, using one edge per split B. Its underlying simple graph is connected with at least three vertices. Pick split B,D for two adjacent different unordered projected pairs; these give a physical path on three A and two B. In each pick one occurrence on its smaller side first, breaking ties arbitrarily. If these two choices are nonparallel in the normalized positive/negative tile graph, they are a forest. One can then choose the larger-side occurrence of each B,D in succession, preserving the normalized forest. In a forest of e edges, a matching contains at most e edges with both ends in the same forest component: sum floor(v/2)≤v−1 over nontrivial components. Each of the two larger-side groups is a matching with at least four edges and so escapes at every step, when at most three edges are already used. The selected four edges have the required physical path and normalized forest.

Suppose no such seed exists anywhere. For each adjacent pair of distinct projected edges every pair of choices from their smaller sides must then be parallel as normalized interfaces. A matching containing two or more edges cannot consist of multiple edges with identical endpoints. Thus each smaller side is a singleton and these singleton corridors have the same normalized positive/negative tile pair. This propagates throughout a component, including all parallel copies of a projected edge: every underlying edge has an adjacent different edge, and the line graph of the connected underlying simple graph is connected. A physical A can consequently be on the singleton (minority) side at most once, as it occurs exactly once on that common positive tile.

Assign each split B to its majority A and every unsplit B to its unique A. For each A let k count its assigned B, h count the split cases among those, l count its minority occurrences, u count original deleted incidences at A, and v count deleted incidences at the assigned B. Counting good occurrences at A gives

    q = p k + l − h + u − v.

The integer q−pk≤1+b<r at every A, so its residue r modulo p forces q−pk≤r−p<0. But the sum of q−pk is zero: there are p A sectors and the assigned counts total q. This proves that a three-center seed exists.

## Filling out the Bezout counts

Let the seed use s∈{1,2} physical B sectors and e=2+s≤4 edges. For the three chosen A there were originally 3q edges. Delete bad corridors, the s occupied B sectors, and all positive tiles already used. The last restriction removes at most 2e additional incidences: each used positive tile has at most three edges at these A and the e seed edges are already removed. The remaining graph on positive tiles and B sectors has at least 3q−b−ps−2e ≥ p(y−s)+δ−b−8 edges and maximum degree at most p. Since b+8<p+δ it has a matching of size at least y−s by König's theorem. Use that many edges; their B sectors add fresh leaves to the physical tree and their distinct, unused positive tiles preserve the normalized forest. The resulting physical tree has three A and y B. The good-corridor planar complement argument and ordinary triangle-row contraction in the preceding note now give determinant ±(3q−py)=±1. W01's original geometric hypotheses and credits there apply here as well.

The program `python3 three_center_seams.py` selects actual sector and source tile labels on 490 socket pairings with maximal permitted bad counts. It checks both forests by a fresh union-find test. Half the examples use a three-sector star; the other 245 use a four-edge path. The finite check is independent of the proof of existence and does not assert realizability of every socket permutation by a sphere. The uncollared two-center argument is at `a20937007cd4bb9d1850c2fe74173fce96e10566`. The arbitrary-degree collared result is at `56fa07c2236b320db7f8e33ed0c1003cccf9bae4`.
