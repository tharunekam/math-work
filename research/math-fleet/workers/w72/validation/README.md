# Exhaustive check of finite Sidon repair

Run `python3 check_repair.py` in this directory. The script checks every ordinary Sidon subset of the interval from 0 through `M - 1` for `0 ≤ M ≤ 15`. It uses the empty interval at `M = 0`.

For each subset, it records the endpoints of the smaller positive difference in each pair of differences summing to `M`. Equal differences count when `M` is even. The script deletes the upper endpoint of each recorded difference, tests all unordered pair sums modulo `M` (including repeated marks), and checks the cardinality bound.

```text
Ordinary Sidon subsets checked: 4358
Subsets with cyclic collisions: 2282
Subsets with a half-modulus difference: 740
Cyclic projection criterion and cardinality repair passed.
```
