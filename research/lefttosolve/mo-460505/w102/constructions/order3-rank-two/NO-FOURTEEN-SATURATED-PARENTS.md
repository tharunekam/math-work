# Complete four-deletion exclusions for all six saturated parents

Continuation of NO-FOURTEEN-PARENTS345-SECTION.md at 22f75811d020995e49a16d45530a37ba6bbfa77b and the earlier NO-FOURTEEN-PARENT2-SECTION.md. Scope: the residual order-three Jordan type (3,3,1) within the 2187-point regular ternary translation model, not the registered unrestricted existence problem.

The independent pair-based C++ replay at 05582e0359b82596cf7f2000d8345b601a91502c uses the explicit three orbit points, eligible physical point pairs and their complementary points, and directly evaluates the three automorphism images in each dual incidence certificate via the binomial formula. It uses the same proved chart/layer/section capacities and exact incidence cuts as the full-line implementation. Opposite greedy-color order and efficient bitset traversal give a separate traversal. The cut threshold is 33 and the multiset size 168, so the inequality 168*24>108*33 rules out a completion containing no witness. Base-point cut coefficients are asserted directly.

All these commands exited zero:
```
g++ -O3 -std=c++17 verify-fourteen-all-parents-pair-replay.cpp -o pair-replay
./pair-replay 5
./pair-replay 1 50 300
./pair-replay 1 300 3060
./pair-replay 0 0 100
./pair-replay 0 100 1000
./pair-replay 0 1000 3060
```

| Parent | Half-open interval | Rows | Nodes | Cut-pruned nodes | Leaves | Candidate min/max |
|---:|---|---:|---:|---:|---:|---|
|5|[0,3060)|3060|9686515|679034|0|112/128|
|1|[50,300)|250|316474|9253|0|136/142|
|1|[300,3060)|2760|3705805|73497|0|136/144|
|0|[0,100)|100|471152|13202|0|160/164|
|0|[100,1000)|900|3760372|68255|0|160/164|
|0|[1000,3060)|2060|9152406|108992|0|162/166|

The earlier full-line run on parent 1 [0,50) completed 50 rows with zero leaves. Every index in [0,3060) for each of parents 0 and 1 now has a completed exact run. Parent 5 now has two independently generated physical graphs with zero leaves and agreeing candidate extrema. Parents 3 and 4 were independently checked in the preceding receipt, and parent 2 in NO-FOURTEEN-PARENT2-SECTION.md. The six saturated parents' four-deletion families, comprising 18,360 physical deletion rows before equivalences or overlaps between parents, are therefore excluded. No fourteen-label section that is not a subset of a saturated parent is excluded by this claim. Independent complete replays of the new parent 0 and 1 intervals remain desirable.

Compiler GCC 14.2.0; SHA256 of executed pair-replay source b990a26d80806c6757a8685e20438b4e84ffc74ef0b11a3fa9aa199a64c0a5cd; Git blob 3cb5ea70841e415512d2d740a0bb2c22f28b7354, matched by exact readback. The earlier whole-parent timeout on parent 1 supplies no coverage and is superseded by the complete disjoint intervals here.

No Lean-kernel verdict, unrestricted proof, upstream submission, or change in construction search reservations is claimed.