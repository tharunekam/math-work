# The eleven remaining bare systems are pairwise nonisomorphic

An arbitrary relabelling of the 2,187 points cannot identify two of the eleven residual partial Steiner systems. None of them is isomorphic to any of the 27 excluded bare systems either. These assertions concern isomorphism of the specified partial incidences. Two different partial systems could still occur in a single completion. [Pair comparison](bare-root-affine-equivalences.json) · [Horizontal graph certificate](bare-root-incidence-rigidity.json)

Join two vertices by an edge if they occur together on a prescribed triple. Above each horizontal point of the 729-point quotient are three vertices with the same closed neighborhood. Two distinct horizontal points cannot give the same neighborhood. In the quotient these neighborhoods are translates of a 73-point set (the 72 nonzero cap differences together with zero). Invariance of a 73-point set under any nonzero translation would make its size divisible by three. The three-point fibres are therefore intrinsic to the incidence diagram, so any incidence isomorphism induces an isomorphism of the 729-vertex quotient graphs.

A nine-point clique in a quotient graph is a translate of the marked cap K or its negative. The earlier clique audit enumerates every nine-clique through zero and finds exactly the 18 translated representatives for each of the three cap types. Consequently an arbitrary graph isomorphism can be followed by a translation and possibly negation to send the marked source cap onto the marked target cap. Both normalizations are quotient graph automorphisms.

Test the 9! possible cap correspondences. For each quotient vertex, record which of the nine marked points lie in its closed neighborhood. A correspondence must preserve the numbers of vertices with each subset and the numbers of edges between every two such subsets. No correspondence passes between different cap types. Within the three types 144, 36 and 16 pass, respectively. Every passing correspondence is the restriction of an affine map. Moreover, after coloring the nine cap points individually and refining by the multisets of neighbor colors, all 729 quotient vertices have distinct colors. A correspondence therefore extends to at most one graph isomorphism. The affine map determined by its cap correspondence maps cap differences to cap differences and realizes that isomorphism. All quotient graph isomorphisms are thus affine.

An incidence isomorphism may still permute the three points above each horizontal vertex separately. For a fixed pair of neighboring fibres it permutes their nine cross-pairs bijectively. Hence the multiset of the projected third points must be carried to the corresponding multiset of the target. Equivalently the sums of the three projected vertices transform by the linear part of the horizontal affine map, since triple sums cancel its translation in characteristic three. Each of the three possible vertical differences occurs exactly three times among the nine pairs. The earlier exact comparison checked these multiset conditions on all 39,592 candidate horizontal maps. None passed in the 55 comparisons within the residual set or the 297 comparisons with the excluded set. This gives the asserted nonisomorphisms without assuming a linear vertical coordinate change.

Run the first checker to reconstruct the original tables and projected multisets and the second to verify the graph argument. Both require NumPy.

```sh
python3 compare-bare-sample-caps.py
python3 bare-root-incidence-rigidity.py
```
