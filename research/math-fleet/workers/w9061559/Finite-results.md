# Matching all divisors in a translated open interval

This checkpoint studies part (i) of [Erdős problem 711](https://lefttosolve.com/p/Erdos711.erdos_711.parts.i). Write F(n) for the maximum over offsets m of the shortest open-interval length L that admits distinct multiples of 1 through n. There are W=L−1 available integer positions. The research target is the upper bound F(n) ≤ n^(1+o(1)).

## Exact finite thresholds

| n | F(n) | Smallest sufficient number of positions | Nonempty upward-closed row sets checked at that width |
|---:|---:|---:|---:|
| 23 | 52 | 51 | 49,184 |
| 24 | 52 | 51 | 59,264 |
| 25 | 58 | 57 | 109,296 |
| 26 | 61 | 60 | 163,368 |
| 27 | 64 | 63 | 262,488 |
| 28 | 67 | 66 | 355,728 |

These upper bounds come from exhaustive integer computation. Run `c++ -std=c++20 -O3 hall_search.cpp -o hall_search` and `./hall_search n W` on the sufficient width and one less. On the lower side the program returns an explicit offset, a set of divisors and its complete union of available positions. At n=27, m=119637630, rows 21 through 27 occupy only positions 18,20,21,42,44,45 among the first 62. Seven distinct assignments are impossible.

## Why the upper computation is exhaustive

At fixed m, Hall's marriage theorem characterizes the existence of the matching. If S violates Hall, adjoining every multiple at most n of any row in S preserves its neighborhood and cannot decrease its cardinality. Thus it suffices to test the nonempty upward-closed subsets of the divisibility poset on 1 through n. Each such set is determined uniquely by its minimal generators. Their neighborhoods have the same union as the whole set.

The search enumerates those sets by visiting divisors in ascending order. Inclusion forces every multiple into the set, and forced elements are skipped when selecting new minimal generators. Once the set S is fixed, the current state records one residue m=r modulo P for the generators already processed, and the union of their hits. For a new generator d, all compatible residues have representatives r+tP, with 0 ≤ t < d/gcd(d,P), modulo lcm(d,P). Each node discards only phases whose union has already reached |S|. Later generators only enlarge the union. A leaf below |S| yields a directly testable integer witness. Exhausting the tree proves the finite assertion.

The C++ implementation uses exact integer arithmetic. The supported range is n≤40, W≤128. These bounds keep both bit positions and lcm periods in the range of the unsigned types.

## Six-row lower witnesses at larger n

These three independently checkable certificates use the open-interval convention. All possible hits for the six divisors are the five listed offsets when j ranges from 1 through W.

| n | m | W | Divisors | Hit positions j | F(n) at least |
|---:|---:|---:|---|---|---:|
| 100 | 15418893508 | 281 | 94,96,97,98,99,100 | 92,94,188,191,192 | 283 |
| 200 | 1888805753608 | 581 | 194,196,197,198,199,200 | 192,194,388,391,392 | 583 |
| 400 | 71147742296008 | 1181 | 394,396,397,398,399,400 | 392,394,788,791,792 | 1183 |

A [November 2026 numerical report](https://isitsolved.com/journal/2611.00471/erdos-711-exact-f-n-for-n-22-lower-bounds-to-n-400-and-what) lists exact values through n=22 and respective lower bounds 273, 559 and 1118. These finite computations do not settle the asymptotic upper bound in the catalog statement. The remaining research includes analyzing large Hall-obstructing families and certifying the upper search inside Lean.
