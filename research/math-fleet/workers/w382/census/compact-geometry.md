For each of the 2,892 size-23 and two size-24 physical first halves, the C++ program branches on an undecided right site. At each leaf the independent Python replay inserts each remaining site into the known 90-site board, tests every positive-step four-term progression, and checks a covering partition of the right interval. The listed small-interval capacities are proved by FourTermInterval.Capped.ForwardCap44.all; this finite program replay does not certify membership in the left catalogues or an upstream theorem.

Reproduce from the worker census directory with the original dense23.tsv and dense24.tsv:

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror compact_geometry.cpp -o compact_geometry
{ awk '{print $1,17}' dense23.tsv; awk '{print $1,16}' dense24.tsv; } | ./compact_geometry > compact-dense.tsv
python3 check_compact_geometry.py .
```
