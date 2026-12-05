# Exhaustive unequal-ring subsets of size eight and above

This replay regenerates all five earlier exact distance partitions and compares every reported minimum, subset count and palette digest at sizes 8, 9 and 10. A separately written C++ program walks subsets in Gray-code order, tracking colour multiplicities by incident edge insertions and removals. It also covers every larger subset through the full configuration and generates the previously unfinished (6,9) order pair. The proof of coverage for the exceptional and generic phase cases is in README.md. Its counting argument applies for every n ≥ 8.

The six order pairs have 657 exact partitions in total. All 13,929,816 tested partition/subset instances have at least two distances of multiplicity at most the subset size. The (6,9) component covers 162 partitions and 6,350,886 subsets with the optional centre. The geometric family permits arbitrary positive radii and arbitrary relative phase. This is an exact symbolic calculation with a separate combinatorial replay. The unrestricted planar conjecture and formal Lean certification of this family remain open.

Commands used with Python 3.12.16, SymPy 1.14.0 and g++ 14.2.0:

```sh
g++ -std=c++20 -Wall -Wextra -Werror -O2 subsets.cpp -o subsets
python replay.py --baseline receipt.json --checker ./subsets 3,6 4,6 4,8 5,10 6,8 6,9
```

Both commands returned exit 0. The per-order, per-size standard output is in replay.jsonl (SHA-256 9b4aaa0695fee7f9cc1078e716444bfcdff41c62833b310066cfce7c52abcf85). Standard error was empty. The five-order baseline came from commit 8b58361fdeb1b500ab425880817d5ecff2c18cba.
