# The prime 29 is compulsory at rank 44

If a positive integer n has exactly 44 distinct prime factors and contains a gap of width at least 616 between consecutive coprime residues, then **6,469,693,230 divides n**. Thus every such n is divisible by all ten primes from 2 through 29. This strengthens the preceding threshold theorem through 23. The distinction between a fixed primorial and an arbitrary 44-factor modulus is essential here: 29 belongs to every qualifying support.

## Finite reduction

The companion result already forces 2 through 23. Suppose 29 is absent. After removing the 2-row, the remaining 43 primes must cover 307 consecutive half-indices. The seven rows 3, 5, 7, 11, 13, 17 and 19 have a simultaneous CRT representative a modulo 4,849,845. If their forbidden classes are −a, the remaining half-indices x are precisely those in [1,307] for which gcd(a+x,4,849,845)=1. The two representatives a and −a−308 are equivalent by reflection. The verification covers all 2,424,923 reflection orbits.

There are 36 remaining labels. A new prime at least 307 covers at most one site; each affordable singleton is kept available at every branch. Each compulsory row must have at least two sites hit only by that row. Otherwise a fresh prime greater than 307 could replace it and give a gap-616 rank-44 modulus missing a compulsory factor. The earlier threshold results for 2 through 23 apply to all such moduli. At a partial assignment, the presently private sites form a superset of the final private sites. Every later choice must leave enough of them.

A row with fewer than two newly covered sites is no better than an available singleton, except that a compulsory row with fewer than two possible private sites is impossible. For each candidate prime q, recording the greatest number of currently uncovered sites in one q-class bounds its potential contribution. The direct search uses the largest feasible contributions under the remaining row count and exhausts all assignments not excluded by this bound. It handles mandatory 23 explicitly and excludes the missing prime 29 throughout.

## Strict integer certificates

For each residual site choose an integer weight between 0 and D inclusive. A singleton can cover at most D weight. For each possible small prime, enumerate its residue classes that hit at least two residual sites and spare at least two presently private sites of every already mandatory row. Let M(q) be the maximum weight of such a class. Each optional q contributes a premium of at most max(0,M(q)−D) above the singleton baseline. A mandatory row q contributes at most M(q)−D. If it has no permissible class, the branch is impossible. A strict excess of total residual weight over the sum of these allowances certifies exclusion by integer arithmetic.

For 39 seven-prime phases this first relaxation needs refinement. Split each over all 23 assignments of the mandatory prime 23. Ten eight-prime lifts use one further disjunction: omit 31 or choose one of its 31 residue classes. For this last search one may choose an omitted-29 cover minimizing the number of selected optional primes below 307, while preserving the eight fixed CRT classes. Every selected small optional row must then have at least two genuinely private sites, since replacing a row with at most one private site by an unused larger prime would decrease the minimum. This applied to a selected 31-row justifies its two-site requirement even though 31 is not assumed compulsory.

| Method for the seven-prime phase | Number of reflection orbits |
| --- | ---: |
| Initial capacity bound | 2,184,339 |
| Complete finite search | 238,306 |
| First strict integer certificates | 2,009 |
| Additional strict integer certificates | 230 |
| All 23 CRT lifts | 39 |
| Total | 2,424,923 |

The 39 final disjunctions comprise 897 eight-prime lifts: 787 direct searches, 100 strict integer certificates and 10 full disjunctions on 31. The compact certificate file supplies exactly the 2,278 seven-prime phases left by the budgeted direct search. All weight inequalities, congruence labels, finite budgets and branch counts can be replayed from the files in this directory.

For the numerical result run `c++ -std=c++17 -O3 -Wall -Wextra -Werror reverse.cpp -o check` and `python3 verify.py ./check`. The C++ traversal visits classes in descending order; the generator used ascending classes. The archive of incremental per-range results and source precedes the compact package at [the immutable worker checkpoint](https://github.com/tharunekam/math-work/tree/d0e23c5cd7d6aed1494052797eeeb4bfdd3d3003/research/math-fleet/workers/w388/verification/wheel-gap-census/compulsory-extensions/rank44-29).
