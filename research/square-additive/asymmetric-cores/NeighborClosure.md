# Four-neighbor closure and the larger-denominator pilot

The five-class second layer and ten remaining first-layer classes were each scanned on all three four-label subsets retaining their chart's integral anchors, with every reduced root denominator through 100,000. Those scans produced nine fresh affine-square classes. Applying the same operation to those nine gave one more. The following generation returned no new class. The final union contains 172 distinct fourth-neighbor observations and 1,512 marked five-label classes including the original registry. The closure refers to these specified chart choices and denominator bands.

Each of the final ten classes was also checked directly on all five labels through denominator 1,000,000. The search recovered the expected 40 known columns. The ten new classes yielded no fifth. The preceding 47 classes had already passed the same direct test. The evidence bundle contains native output and verified JSON records for each generation.

For an independent diagonal extension of the original search box, all 370 primitive asymmetric cores with largest root through 60 were rerun with both side denominators through 1,200. Both orientations were checked for a complete three-by-three common-neighbor graph, which would give all 25 required squares. Only mixed rectangles with a selected root denominator above the old ceiling of 240 were recorded. A complete mixed graph crossing that ceiling has a three-by-two subgraph containing its new vertex, so the output filter preserves every new possible witness.

The core graphs contained 4,540,525 exact edges and produced 162 new rectangles crossing the old ceiling. Independent checks on all 20 cells of every rectangle yield 134 further distinct five-label sets relative to the 1,512-class registry. Of these, 117 exceed both normalized height 7,000 and primitive minimum gap 1,000,000. No fifth was found in the larger pilot graph. A separately running campaign increases the largest core root; its shapes must be compared with the 134 before aggregating class counts.

The two compressed marked records `extra-split-closure.seeds.json.gz` and `closure-generation-001.seeds.json.gz` give the nine and one. The larger pilot seeds are in `asymmetric-60-1200.seeds.json.gz`. The combined replay data are in `neighbor-closure-evidence.tar.gz`. The core-graph executable accepts the previous denominator ceiling as its optional second argument.

```sh
d=research/square-additive/asymmetric-cores
g++ -O3 -std=c++17 "$d/asymmetric_graph.cpp" -o ./asymmetric-graph
gzip -dc "$d/asym-60.cores.gz" | ./asymmetric-graph 1200 240 > pilot-extended.raw
sha256sum pilot-extended.raw
```

The expected raw digest is `801f9b32eff6a10f0156725ce0410748c0ebcd0719b1ee1f3318f25afbfbd35d`.
