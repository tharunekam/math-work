# Unrestricted block replacements with a prescribed external plane

Starting from the 114-block packing, [18,26,29,36,39,42] is the only extra six-block compatible with every existing block. The program keeps all 26 secants of the prescribed Steiner triple system and replaces other blocks. For each sampled set of blocks to remove, it enumerates every six-clique in the residual graph of available direction pairs. It then solves the pair-disjoint selection problem on those cliques exactly. The initial greedy phase reached 117 blocks with each of three seeds. A restart run with seed 337 using the saved seed-31 117-block table produced the 118-block witness at iteration 7,562. These are reproducible heuristic construction results; optimality is open.

The preserved 118-block packing covers 1,770 of 2,145 pairs. No six-block can be added to it. In particular, the uncovered directions 3 and 39 have no common available neighbour. Direction118.lean verifies every direction incidence, the absence of repeated pairs, the full inner STS(13), the local lifting template, and this obstruction. Any complete direction design built from this witness must change existing blocks.

The lifted 133-point construction has 2,426 distinct ambient lines covering 7,278 pairs. Its 118 rooted 13-point planes and two disjoint external planes were checked by the independent Python hull verifier, including all 31,200 noncollinear triangles in those planes. There are 1,500 missing ambient pairs. The successful kernel receipt here covers the direction table, template and obstruction. The ambient line list and all 120 planes have a separate direct incidence and hull check. The earlier 114-block construction also has a full Lean check of its ambient line list and both lifted systems.

To reproduce the first 118-block witness on Debian GCC 14.2:

```sh
g++ -std=c++20 -O3 -Wall -Wextra trades.cpp -o trades
g++ -std=c++20 -O3 -Wall -Wextra restart.cpp -o restart
./trades seed115.txt 31 65000 first
./restart first-117.txt 337 7563 restarted
cmp restarted-118.txt directions118.txt
python3 -B ../gluing/lift.py directions118.txt --out reproduced
python3 -B ../gluing/extend.py directions118.txt extension-check.json
lean -DwarningAsError=true Direction118.lean
```
