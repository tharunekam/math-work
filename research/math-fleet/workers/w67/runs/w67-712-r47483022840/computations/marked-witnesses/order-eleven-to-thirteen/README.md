# Sharp small marked bounds and the E168 equality structure

| Order | Marked destinations | Extremal edge count |
|---:|---:|---:|
| 10 | 7 | 68 |
| 10 | 8 | 62 |
| 11 | 7 | 96 |
| 11 | 8 | 91 |
| 12 | 8 | 126 |

For a marked centre c, partition the other vertices into p destinations O and r outsiders R. Only O–R and R–R pairs can occur in its ordinary link. When r=1, its largest possible link is the star with p edges. For the first table row a complete bipartite centre link gives 54+14=68, matching the previous rational upper. For every other listed row the lower construction attaches the triangle-free complete bipartite graph on O and R over an ordinary extremizer at the preceding order.

When r=2 or 3, fix the ordinary family after deleting c and a set of marked destinations. Choose the graph S of internal pairs on the outsiders. An ordinary outsider triple cannot span a triangle in S. The possible neighbours in R of a marked o form an independent set of S intersected with the old o-link. The minimum number of exclusions from its r neighbours is one when this graph is nonempty, with one further exclusion when it is a triangle. Constraints for different marked vertices are independent because O spans no link edges. The program sums these losses exactly from masks of common old neighbours and tests all S.

For F(11,7), the 24 possible centre pairs show that old families of size at most 72 yield at most 96; enumerate E73–75. For F(11,8), the 17 possible centre pairs show old sizes at most 73 yield at most 90; enumerate E74–75. For F(12,8), the 27 possible centre pairs show old sizes at most 99 yield at most 126; enumerate E100–102. The maximizer counts in the receipt refer to tested old flags and report how many achieve the recorded count after optimizing S.

For an E168 family on thirteen vertices with eight destinations, the deletion sum saturates every capacity: 8·130+4·126+136=1680=10·168. The centre deletion is one of the four E136 twelve-point maximizers. Every marked vertex has full degree 38 and every outsider full degree 42. All four old models are 34-regular. Thus each of the eight marked vertices has centre codegree four, using every outsider. Each outsider's centre codegree is eight, all in O. The centre link is exactly the complete bipartite graph K8,4. Conversely every such choice extends any E136 extremizer without forming a tetrahedron. There are 1,980 labelled marked-set choices over the displayed ordinary representatives.

Run `python verify.py seeds10_100.gz seeds11_133.gz zip12.json.gz` and compare its stdout with the receipt.
