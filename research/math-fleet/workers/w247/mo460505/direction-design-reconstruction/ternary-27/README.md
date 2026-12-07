# Unique reconstruction on both sides of the 27-point maximal arcs

Each of the three Zagreb Steiner 2-(66,6,1) designs has thirteen 27-point maximal arcs. Every block meets such an arc in zero or three points. For every one of these 39 arcs, the design can be reconstructed in each of the following two ways.

* Retain the 117 blocks meeting the arc, including their six point labels. There is exactly one way to insert the 26 missing exterior blocks.
* Retain the 39 labeled exterior points, the 26 blocks lying entirely among them, and the three exterior points on each of the other 117 blocks. There is exactly one way, modulo relabeling the 27 missing points, to restore the incidences of the arc with those blocks.

| Source design | Candidate exterior six-blocks | Exterior completions | Candidate missing-point pencils | Restorations of the 27 points |
| --- | ---: | ---: | ---: | ---: |
| Zagreb 1 | 1,757 | 1 | 408 | 1 |
| Zagreb 2 | 1,764 | 1 | 378 | 1 |
| Zagreb 3 | 1,754 | 1 | 330 | 1 |

By enumerating the zero-one vectors of its ternary incidence kernel, the checker recovers all thirteen arcs in each design. It verifies that the published order-thirteen automorphism acts transitively on these arcs, which makes one representative per design sufficient.

For the exterior blocks, join two exterior points if none of the 117 retained rows contains them both. This gives a 20-regular graph on 39 vertices. A missing block must span a six-clique, and the 26 missing blocks must partition all 390 edges. Direct enumeration recovers the 26 original blocks in the unique edge partition for each case.

For the interior points, a missing point must meet each exterior point exactly once. Its thirteen incident exterior triples therefore partition the 39 exterior points. Enumerate every such partition. Two chosen partitions must use exactly one common row, since a pair from the arc occurs on one block. Every one of the 117 rows must occur in exactly three chosen partitions. A branch on a surviving partition either takes it and enforces these constraints, or leaves it out. In all three instances the only possible set of 27 partitions is exactly the set of original point pencils.

The calculations provide positive calibrations for the [split-arc construction](../../disjoint-plane-walks/split-arcs.md), whose exterior stage also requires a six-clique decomposition on 39 points. The result applies to the three specific designs and all their maximal 27-point arcs.

```sh
python3 reconstruct.py > replay-again.jsonl
cmp replay.jsonl replay-again.jsonl
```

[Standalone replay](reconstruct.py) · [Complete counts and representative arcs](replay.jsonl) · [Developing blocks](../historical-bases.json)
