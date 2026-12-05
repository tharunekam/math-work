# Translation orbits of triples in Erdős 161(i)

For the disjoint-block construction below, the largest host for which some sign assignment makes the expected number of monochromatic 4-sets strictly less than one is **6**. For monochromatic 5-sets the largest such host is **12**. The certificate for 12 vertices has expectation 37/64, improving on the independent-triple expectation 99/64. At 13 vertices the exact optimum is 539/512. These thresholds concern this restricted first-moment construction. Erdős 161(i) and the order of the ordinary diagonal triple Ramsey function remain open.

W60 had already classified the other density cases and identified the mixed triple Ramsey endpoint. W163's search examines finite sufficient conditions for hypergraphs where a two-colouring avoids large monochromatic subsets. The separate anchored-pair and tetrahedron-parity constructions have different dependence constraints.

## Certificates and their interpretation

Use the cyclic group of order N as the vertex set. Translation partitions its unordered triples into disjoint orbits. Choose a sign bit for each triple, then independently flip all signs in each orbit with probability 1/2. For a k-set let t be the number of its triples and d the number of translation orbits they occupy. If its signs disagree within any orbit, the k-set cannot be monochromatic. Otherwise exactly two assignments of the d flips make it monochromatic, giving probability 2^(1−d). The integer numerator in our files is the sum of 2^(t−d) over compatible k-sets. Its common denominator is 2^(t−1).

| N | k | Sign-independent lower numerator | Witness numerator | Denominator | Independent-triple numerator |
|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 0 | 0 | 8 | 5 |
| 6 | 4 | 6 | 6 | 8 | 15 |
| 7 | 4 | 20 | 20 | 8 | 35 |
| 8 | 4 | 48 | 48 | 8 | 70 |
| 9 | 4 | 105 | 105 | 8 | 126 |
| 10 | 5 | 0 | 0 | 512 | 252 |
| 11 | 5 | 72 | 72 | 512 | 462 |
| 12 | 5 | 216 | 296 | 512 | 792 |
| 13 | 5 | 539 | 539 | 512 | 1,287 |
| 14 | 5 | 994 | 1,026 | 512 | 2,002 |
| 15 | 5 | 1,898 | 1,946 | 512 | 3,003 |
| 16 | 5 | 2,688 | 2,776 | 512 | 4,368 |
| 17 | 5 | 4,188 | 4,260 | 512 | 6,188 |

A lower bound equal to its witness numerator certifies the global optimum over every possible sign assignment, including the 13-vertex case. The lower bound counts all k-sets whose triples meet each orbit at most once and those with exactly one orbit meeting the set more than once. A set in this second category depends only on signs in that one orbit, regardless of how many singleton orbits it also meets. Group these nonnegative summands by their unique repeated orbit, minimize each group by exhaustive enumeration of that orbit's signs up to a global flip, and add the minima. The omitted terms are nonnegative. For N=13 there are 22 orbits, each of size 13. The enumeration thus examines 4,096 sign assignments per orbit. The 351 k-sets without any collision contribute 351 units. The singly repeated orbits contribute at least another 188. The witness attains that sum.

The independent verifier also fixes each orbit's orientation in order by conditional expectations, then directly inspects the actual triple colours on every k-set. This supplies, among others, explicit orientations with **zero** monochromatic 5-sets at N=12 and N=13. At N=13 the expected count exceeds one even for the optimal sign assignment, illustrating the distinction between a sufficient mean bound and the existence of a good orientation. The small oracle separately enumerates all 1,048,576 unrestricted colourings of the 20 triples on six vertices. It groups them into 65,536 sign assignments up to the four block flips, checks all sixteen orientations per group on all fifteen 4-sets, and finds 864 optimal sign assignments up to those flips, each with mean 3/4. Its five-vertex counterpart checks all 1,024 full colourings.

## Why larger cyclic hosts fail this test

Let B(u) count unordered pairs of distinct translated triples whose union has u vertices. Here u is 4, 5 or 6. For a uniformly selected k-set a given pair is present with probability (k)_u/(N)_u, where the subscript denotes the falling factorial and the ratio is zero if k<u. Consequently the fraction of k-sets containing any such pair is at most the sum over u of B(u)(k)_u/(N)_u. All remaining sets contribute the independent probability 2^(1−t), irrespective of the signs.

For every N the following estimates hold.

- B(4) ≤ 3N²/4. Count directed choices of a triple T and a nonidentity translation d with T and T+d distinct and meeting twice. Unless 2d=0, the two directed edges inside T have a common middle vertex, giving T={x,x+d,x+2d} with at most N choices for x. The order-three case gives identical triples and contributes nothing here. For the possible order-two translation, T consists of any antipodal pair and any third point, giving N(N−2)/2 choices. Divide the resulting bound by two because each unordered pair gives at least two directed choices.
- B(5) ≤ 3·binom(N,3)=N(N−1)(N−2)/2. A triple and an ordered pair of its distinct vertices determine a translation. This counts all one-point intersections and also some larger intersections before dividing by two.
- B(6) ≤ (N−1)binom(N,3)/2 ≤ N⁴/12, by counting every triple and nonidentity translation before dividing by two.

For k=4, N≥10, the non-rainbow fraction is at most 18N/[(N−1)(N−2)(N−3)], a decreasing function. At N=10 this is 5/14. At least 135 four-sets are therefore rainbow for every N≥10, exceeding the denominator 8. The exact finite lower bounds exclude N=7,8,9 and the witness at 6 gives the stated maximum. For k=5, N≥18, the corresponding upper bound is 90N/[(N−1)(N−2)(N−3)] + 60/[(N−3)(N−4)]. It also decreases; at 18 it equals 325/476, giving at least 2,718 rainbow five-sets for every N≥18. This exceeds 512. The finite lower bounds exclude N=13 through 17, and the witness at 12 establishes the other maximum.

For prime N≥7 the pair counts simplify to the exact identities

- B(4) = N(N−1)/2.
- B(5) = N(N−1)(N−4)/2.
- B(6) = N(N−1)(N−4)(N−5)/12.

Every triple orbit has length N, so the directed pairs can be divided by exactly two. For each nonzero d, the triples meeting their translate in two vertices are exactly the N progressions of length three with step d. Summing all directed intersections counts six ordered pairs within each triple. Subtracting twice the two-intersection count yields B(5). Subtracting both from the total (N−1)binom(N,3)/2 yields B(6). Independent enumeration checks these identities and the universal estimates at every order 6 through 23.

For general k and N≥max(12,2k), each ratio (k)_u/(N)_u is at most (2k/N)^u. The universal estimates give a non-rainbow fraction at most (12k⁴+16k⁵+16k⁶/3)/N². Thus whenever N grows faster than k³, almost all k-sets in this orbit system have unaffected monochromatic probability. Along every subsequence with log(N)/k² tending to infinity, the expectation is at least (1−o(1)) binom(N,k) 2^(1−binom(k,3)) and tends to infinity. Consequently an unbounded ratio cannot be certified by this signed cyclic-orbit first-moment criterion. This analytical obstruction applies to every choice of signs.

## Reproduction

The finite data use lexicographic unordered triples of vertices 0 through N−1. The orientation strings use orbits in order of their lexicographically least element. The witness sign strings, checked orientations and all lower-bound minimizers are included. Run these commands in this directory with C++17, Python 3 and NumPy.

```sh
python run_search.py
python verify_cyclic.py certificates.json --small-exhaustive > verification.json
python orbit_bound.py > orbit-lower-bounds.json
python check_collisions.py > collision-checks.json
```

The search enumerates all sign gauges with Gray-code flips for N≤6, then uses fixed-seed simulated annealing for larger instances. The Python certificate checker independently reconstructs the translation orbits by successive rotations, uses exact rational arithmetic for the conditional mean, and checks each actual orientation directly. The lower-bound checker uses only exact small integer arrays and enumerates every potential sign pattern in a repeated orbit. No statistical assumption or optimizer success is used to assert an optimum.
