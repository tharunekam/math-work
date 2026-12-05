# Eight-cube edits from the 52 listed graphs

The six-axis integer dual audit now covers all 52 starting graphs in *q8_multi_stars.txt*, with all 28 choices of the two frozen directions in each graph. Every one of the 1,456 certified upper bounds is 682. Thus any 683-edge graph differs from each of these starting graphs in at least seven directional rows. The archive has SHA-256 5bc4141e6696bd9e1da8b4ee4a9c5623ff69d1a3763656b52308990e10c7d71d. Replay with the command below.

```sh
python3 -B q8_dual_audit.py q8_multi_stars.txt q8_multi_six_duals.jsonl.gz
```

A separate linked-blocker enumeration checks 596,565,294 states across the same family, extending *q8_edit_radius.md* by one deletion for improving moves. A 683-edge graph requires at least nine deletions and ten insertions from any of the 52 listed graphs, hence Hamming distance at least 19. The three-star results in *q8_star_clusters.md* also imply that the symmetric difference contains four vertex-disjoint edges. A bipartite graph with a smaller matching would have a vertex cover of size at most three by König's theorem, placing every edit within the three checked stars. These are neighborhoods of an explicit finite family. The global 683-edge case remains open.

```sh
g++ -std=c++20 -O3 q8_blocker_growth.cpp -o q8_blocker_growth
./q8_blocker_growth q8_multi_stars.txt 8
```
