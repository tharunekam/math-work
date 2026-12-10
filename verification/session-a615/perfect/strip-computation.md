# All-perfect strip computation

The graph-theoretic premise and the six-rung initialization are given in
strip.md. Compile strip_complete.cpp with g++ -O3 -std=c++17.
The numerical program uses the V8 incidence propagation of the domains
directory, beginning with all rail pairs x_i and y_(i±2) marked distant.
No result in this file is a certified Lean mask.

Mode 4 uses shifts, reversal and rail exchange to keep only initial segments
that can minimize the order-of-first-appearance word of a periodic strip.
Mode 5 disables all three of these symmetry comparisons. It still labels
unseen vertices on each color in order of first encounter, which is simply
a choice of names. Repeated unordered rail pairs trigger an unrestricted
completion search, including unused vertices. Unassigned labels of each
color form one orbit for the next free choice. The terminal bound in each run
is strictly greater than the last reached depth in both runs. A reported
overrun or nonempty terminal frontier would invalidate this test.

Columns are rung count, extensions tried after any canonical test,
distance/degree rejections, accepted partial graphs and closing pairs.
Every closure line includes its independent residual state count, budget
overruns and complete models. On the normalized run the 14 closures took
481 residual states. Omitting all three symmetry comparisons gave 70
closures in 14,950 states and 719 residual states. Both found zero models,
without reaching time, depth or node limits.

## Program invoked with 24 5 400000

```
solve 15 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,27
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,27
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,27
solve 10 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,28
solve 8 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,27
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,28
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 8 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,27
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,28
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 15 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,27
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,28
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,28
solve 10 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,29
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,27
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,27
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,27
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,27
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 137 over 0 solutions 0 close 8 from 0 twist 1 sizes 20,20
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 15 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,27
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,27
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,27
solve 10 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,28
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,28
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,28
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 10 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,29
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 166 over 0 solutions 0 close 10 from 0 twist 0 sizes 25,25
solve 15 over 0 solutions 0 close 10 from 0 twist 1 sizes 25,25
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 10 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,28
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 10 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,29
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 3 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 45 over 0 solutions 0 close 12 from 0 twist 0 sizes 30,30
solve 55 over 0 solutions 0 close 12 from 0 twist 1 sizes 30,30
solve 7 over 0 solutions 0 close 14 from 0 twist 0 sizes 35,35
solve 7 over 0 solutions 0 close 14 from 0 twist 1 sizes 35,35
6 0 0 1 0
7 4 0 4 0
8 23 0 23 0
9 87 4 83 1
10 352 110 242 0
11 1521 853 668 2
12 5903 4184 1719 0
13 23118 19815 3303 51
14 63273 58094 5179 0
15 150747 147923 2824 16
16 66734 65898 836 0
17 20642 20584 58 0
18 1704 1694 10 0
19 392 392 0 0
complete 14950 visits 1617203 steps 9.502473 seconds
```

## Program invoked with 22 4 200000

```
solve 15 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,27
solve 2 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,27
solve 10 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,28
solve 8 over 0 solutions 0 close 12 from 0 twist 0 sizes 27,27
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 28,28
solve 6 over 0 solutions 0 close 12 from 0 twist 0 sizes 29,29
solve 2 over 0 solutions 0 close 14 from 0 twist 0 sizes 33,33
solve 137 over 0 solutions 0 close 8 from 0 twist 1 sizes 20,20
solve 166 over 0 solutions 0 close 10 from 0 twist 0 sizes 25,25
solve 15 over 0 solutions 0 close 10 from 0 twist 1 sizes 25,25
solve 45 over 0 solutions 0 close 12 from 0 twist 0 sizes 30,30
solve 55 over 0 solutions 0 close 12 from 0 twist 1 sizes 30,30
solve 7 over 0 solutions 0 close 14 from 0 twist 0 sizes 35,35
solve 7 over 0 solutions 0 close 14 from 0 twist 1 sizes 35,35
6 0 0 1 0
7 3 0 3 0
8 9 0 9 0
9 27 1 26 1
10 81 25 56 0
11 263 141 122 2
12 800 566 234 0
13 2437 2050 387 8
14 4782 4240 542 0
15 9584 9336 248 3
16 2140 2082 58 0
17 352 351 1 0
18 2 2 0 0
complete 1687 visits 197252 steps 0.819721 seconds
```
