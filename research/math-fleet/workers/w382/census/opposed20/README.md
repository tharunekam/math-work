# A 21-point half facing a 20-point half

Fix the 22 sites closest to the middle of the facing 45-site half. A three-term progression in the 21-point half forces any continuation in those 22 sites to be vacant. The program keeps borders meeting that condition for at least one of the 8,281,508 input words, then enumerates the progression-free 20-point completions of each border. The recursion discards a branch when the available sites cannot supply its required population. Its 20-site capacity table records the largest progression-free submask of each availability mask.

The reverse test counts 21-point words that can face the forced omissions of each completed 20-point word. The minimum of the forward and reverse counts is an upper bound on the number of jointly compatible pairs. The two directions can select different partners. A universal 90-site upper bound still requires checking common partners, progressions with two sites in each half, and formal completeness.

Pass the directory containing the eight population-21 chunks and their manifest to both scripts. Both commands require a C++20 compiler and Python 3.

```sh
python3 check_sample.py ../population21 sample
python3 run_range.py ../population21 full 0 4194304
```

The independent sample tries all 23 unassigned bits of each selected border and computes forced omissions from progression starts. It compares exact counts and a 64-bit checksum with the recursive search. The first and last range arguments are inclusive and exclusive, respectively.
