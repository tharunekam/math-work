# Complete primorial gap distributions through 59

For each prime cutoff from 31 through 59, the table counts every possible even distance between consecutive integers coprime to the primorial. This extends the directly enumerated distributions through 31. At cutoff 59 the period contains 1,922,760,350,154,212,639,070 starts and 257,227,791,764,815,872,000 units. Two exact counting methods evaluate the full distribution without visiting each start. [Gap multiplicities](periods.json)

Let `G_p(g)` be the number of gaps of size `g` in one cyclic period, and let `E_p(h)` count starts `b` for which all integers in `[b+1,b+h]` are nonunits. Assign a start to the unit immediately before or at it. A gap of size `g` contributes exactly `max(g−h,0)` starts, so the gap table determines every empty-window count. The maximum gap at 59 has 60 occurrences. Ziller and Morack published all 60 sequences in their ancillary file. Our CRT starts independently reproduce their count and include the unit immediately before the first such interval recorded in OEIS A049300. [Ziller and Morack, ancillary data](https://arxiv.org/src/1611.03310v2/anc/remainders.txt) · [OEIS A049300](https://oeis.org/A049300) · [All 60 starts](starts59.txt)

| Cutoff | Largest gap | Occurrences of largest gap | Occurrences two shorter | Occurrences four shorter | Diagonal empty starts |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 31 | 58 | 2 | 12 | 84 | 9,417,336 |
| 37 | 66 | 24 | 48 | 26 | 69,477,700 |
| 41 | 74 | 2 | 48 | 360 | 1,092,041,520 |
| 43 | 90 | 48 | 0 | 0 | 46,509,184,794 |
| 47 | 100 | 24 | 0 | 144 | 1,257,116,309,090 |
| 53 | 106 | 240 | 72 | 372 | 16,173,780,197,108 |
| 59 | 118 | 60 | 36 | 936 | 167,585,515,279,120 |

## Counting gaps

Fix the distance `g`. Each residue class of starts modulo the primorial corresponds by CRT to one chosen covering residue for each prime, with a site `n` covered when `b+n` is divisible by that prime. To count an exact gap we require both endpoints `0` and `g` to survive. For prime `p`, this excludes the residues `0` and `g mod p`. All interior sites must be covered. Since the two endpoints are units, the chosen class for 2 covers the odd sites. Enumerating the allowed choices for 3 and 5 leaves a finite set of even sites.

For small sets of surviving sites we use inclusion–exclusion. For each subset `T`, a prime contributes the number of residues outside those used by `T` and the two endpoints. Multiplying these numbers over the free primes counts all assignments missing every site in `T`. Summing with sign `(−1)^|T|` counts the assignments covering every surviving site. If `2p ≥ g`, distinct even sites of the interior have distinct classes modulo `p`, and none shares an endpoint class. This makes that prime's factor depend only on the size of `T`.

For larger sets we split on a free prime and sum the exact counts of its disjoint residue choices. In each branch, the sum of the largest available class sizes bounds the number of sites that all remaining primes can cover. Branches whose bound is too small contribute zero. Classes hitting no current site have identical descendants and contribute their multiplicity. Inclusion–exclusion finishes small branches. Counts use exact integer arithmetic.

For every cutoff the total number of counted gaps is `φ(P)`, and the sum of all gap widths, with multiplicity, is `P`. Every counted gap has coprime endpoints and a completely covered interior. Consequently an omitted positive gap would violate the total-width identity. At cutoff 43 there are no gaps of size 86 or 88 despite 48 gaps of size 90. At cutoff 47 size 98 is absent. At cutoff 59 every even gap from 2 through 118 occurs. [Counting program](census.mjs)

## Independent checks and the R5 comparison

The Python checker counts covered windows at every integer cutoff and length `X=5,…,60` by propagating nonnegative integer counts of assignments, first by the set of uncovered sites and then by its size. It checks conservation of the number of assignments for each initial profile. It also compares the entire 31-primorial histogram with the previous direct cyclic census, and verifies all 117 interior gcds and both endpoint gcds for every listed maximum gap at 59. The independent forward counts agree with the values recovered from the gap tables at all 56 diagonals. [Independent checker](check.py)

A second full-period computation starts from covered windows and imposes no endpoint conditions. At each prime it counts all allowable residue choices. It uses inclusion–exclusion for short windows, exact branching with a capacity bound for long ones, and a positive recurrence when each remaining class covers at most one surviving site. For every cutoff it agrees with the gap census at every even window length from zero through the maximum gap, 313 counts in total. These even lengths determine the entire distribution because adjacent units have even spacing. [Direct window counter](windows.cpp)

The R5 table groups equal values of `X=x·2^⌊log₂(x)/k⌋` for integer `k≥2`. Extending the previous cutoff 36 to 60 adds 36 comparisons, including 12 with `X>x`. All 36 fail the strict inequality `P_x E_X(X) < P_X` at these finite arguments. Of the 87 grouped comparisons up to 60, 17 satisfy it. The open hypothesis asks for an eventual inequality for each fixed `k`. [All exact comparisons](../diagonal.csv)

Run `node census.mjs | diff - periods.json` from this directory to regenerate every histogram. Run `python3 -I check.py` to reproduce the independent diagonal and gcd checks. From the parent directory run `python3 -I diagonal.py | diff - diagonal.csv` to regenerate the R5 table. Counts in the JSON file are decimal strings so they retain all digits when read by JavaScript.

To rerun the independent full-period check, compile `c++ -std=c++20 -O3 windows.cpp -o /tmp/prime-windows`, run `/tmp/prime-windows > /tmp/prime-windows.csv`, and then run `python3 -I check.py --windows /tmp/prime-windows.csv`.
