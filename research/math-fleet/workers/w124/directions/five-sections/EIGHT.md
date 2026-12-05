# Eight disjoint external planes on 52 directions

This construction uses the first four consecutive 13-direction groups and leaves the fifth group free. The eight fully specified signed planes consist of two opposite sections above each projected system. The eight sets are pairwise disjoint, covering 104 of the 132 nonroot points. All 104 required secants occur, together with the thirteen lines through direction 66, giving 117 six-direction blocks.

The signed sections are lines of a single materialized packing on 133 points. Its 2,406 triples cover 7,218 distinct pairs, leaving 1,560. The independent checker in check.py verifies all 32,500 noncollinear triangle closures across the 117 root planes and eight external planes. It verifies the three-parallel-lines count for each of 32,500 choices of a plane line and an off-line point. For the frozen block set the residual direction-pair graph contains no six-clique, so changing existing secants is essential for a complete development.

EightSections.lean stores the actual external triples and remaining ambient lines. It proves every one of the eight tables covers each of its plane's point pairs, all its displayed triples belong to the concrete ambient list, and the eight point sets are pairwise disjoint. The membership theorem uses propext and Quot.sound. The external-systems theorem uses no axioms. The separate materialized incidence verifier establishes uniqueness of every ambient pair and identifies all 117 root systems. These finite certificates do not establish completeness of the 133-point geometry.

To reproduce from this directory:

```sh
python3 -B four_projections.py 31 30000
python3 -B ../multiple/glue.py model-eight-planes/directions.txt model-eight-planes/sections.json --lines model-eight-planes/ambient-lines.txt
python3 -B check.py model-eight-planes
python3 -B sections_lean.py model-eight-planes EightSections.lean
lean -DwarningAsError=true EightSections.lean
```
