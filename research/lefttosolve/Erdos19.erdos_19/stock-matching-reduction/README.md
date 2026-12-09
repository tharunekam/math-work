# Working reduction for the registered Erdős 19 twelve-site branch

The proposed reduction targets the exact existing H3 and has two child statements. Both concern a partial family of subsets of thirteen points, in which distinct blocks meet in at most one site, every block has size between two and five, the union of large blocks is contained in at most twelve sites, and the total pair savings of the large blocks is at most 23. The first child asks for twelve colors at six through eight large blocks. The second asks for twelve colors at exactly nine large blocks.

For ten or eleven large blocks, a matching can be removed leaving exactly nine. On eleven blocks the two removed members are disjoint triples. The original second-point blocks persist in the partial family. One extra color returns the removed matching. Each new child is stronger on its own inputs than the original thirteen-color target. The partial family in either child may omit pairs, which is important after a deletion.

The current working label is a candidate path. The official main commit and prerequisite blob are pinned in `children.json`. This reduction and its child bindings remain under review by the workers on the existing registered H3 path. The original closed-leaf route is still being checked. 
