# Independent physical coordinate replay in C++

The first **200** canonical one-triple-type matrices with exactly one transversal block orbit have no physical realization. They account for 20,536 normalized two-layer anchors and 733,596,356 exact coordinate-search nodes. The independent C++ implementation reproduces the original JavaScript solver's entire layer-count vector, row-count vector, node total and order on each of the first 140 matrices. A positive Bose test develops to a genuine Steiner triple system on 33 points; the C++ routine verifies every unordered physical pair whenever it finds a complete realization. The remaining 365 matrices of the 565 under investigation are outside this checkpoint.

Build and replay in this directory:

```sh
c++ -std=c++20 -O3 physical.cpp -o physical
./physical < bose-33-input.txt
node search.mjs input 0 200 | ./physical > replay.jsonl
diff first-200-native.jsonl replay.jsonl
```

The development has six layers of eleven points in the target and three layers of eleven in the calibration. It fixes the unique transversal orbit as the zero transversal. The first occupied cell of each other block orbit is translated to canonical origin, and nonzero common multipliers are quotiented on the initial layer. In a new layer every allowed relative coordinate translation is tried, using the smallest current set of admissible shifts first. The used masks exclude repeated differences between pairs of layers. The internal cell profiles exhaust all distinct within-layer differences up to translation. See the [coordinate normalization](README.md) and [original 65-case receipt](first-65.json).
