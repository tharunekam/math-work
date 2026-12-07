# At least two triple-bearing point orbits for an eleven-action

An order-eleven automorphism of a Steiner 2-(66,6,1) design has at least two point orbits that meet some block in three points. The [single- and multiple-spread exclusions](../single-transversal/coordinates/no-invariant-spread.md) leave only zero-spread designs, and the [six-arc calculation](README.md) rules out six arc point orbits. A second complete occupancy and coordinate search excludes five arc point orbits as well.

With five arc rows and one triple-bearing row, the canonical enumeration yields 28 occupancy matrix classes. Twenty-one contain one transversal and seven have no transversal. The independently written C++ row and column canonicalizer reproduces the earlier JavaScript counts and exact serialized rows for the six- and five-arc populations. It visits 28 completed canonical matrices in the five-arc case and 23 in the six-arc case when the transversal count is unrestricted.

On the seven remaining matrices the coordinate solver normalizes fresh row and column origins without a transverse block. It checks every cell translation and every within-orbit difference shape as in the [six-arc replay](README.md). It records 15,203,277 visits and the depth vector [0, 124, 8424, 77426, 1430, 0, 0]. No fifth point row can be placed.

The C++ program below emits one slash-separated matrix per line, in the same order as the JSON array supplied to the Python input printer. The Python command checks equality of all canonical inputs before replaying their physical coordinates.

```sh
c++ -O3 -std=c++20 matrices.cpp -o matrices
./matrices 0 5 five-matrices.txt
python3 -c "import json; assert open('five-matrices.txt').read().splitlines() == json.load(open('five-arc-matrices.json'))"
python3 input.py five-arc-matrices.json | ./physical > five-replayed.jsonl
cmp five-arc-receipt.jsonl five-replayed.jsonl
```

[Canonical matrices](five-arc-matrices.json) · [Native physical receipt](five-arc-receipt.jsonl) · [Independent matrix generator](matrices.cpp)
