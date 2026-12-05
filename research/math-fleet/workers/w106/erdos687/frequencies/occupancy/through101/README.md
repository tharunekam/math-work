# Exact diagonal primorial windows through 101

For every integer $67\le x\le101$, the [occupancy table](diagonal-occupancy.csv) gives every positive count of starts with exactly $k$ units in a length-$x$ window modulo $P_x=\prod_{r\le x,\ r\ {\rm prime}}r$. The 35 distributions contain 743 positive bins. Together with the [earlier table](../diagonal-occupancy.csv), these give all 97 integer cutoffs from 5 through 101.

At each of the eight prime insertions below the mean stays fixed and **every interior convex-payoff comparison is strict**. Write $K_1,K_2$ for the respective unit counts at $p-1,p$. The empty difference in the table equals the number of empty starts modulo $P_p$ minus $p$ times the number modulo $P_{p-1}$. Dividing it by $P_p$ gives the difference of probabilities. The final column counts the integer thresholds $t$ with $\mathbb E(K_2-t)_+>\mathbb E(K_1-t)_+$.

| $p$ | Scaled empty-probability difference | Strict interior thresholds |
| ---: | ---: | ---: |
| 67 | 57,859,455,737,123,746 | 16 |
| 71 | 1,998,542,054,873,079,844 | 17 |
| 73 | 144,909,103,349,135,851,162 | 17 |
| 79 | 3,027,188,131,088,513,173,462 | 18 |
| 83 | 113,072,663,346,588,183,908,138 | 19 |
| 89 | 2,740,272,556,411,850,819,304,334 | 20 |
| 97 | 50,885,360,437,202,538,283,639,946 | 22 |
| 101 | 2,825,574,856,904,687,016,648,927,524 | 23 |

All hinges at and above the largest occupancy are zero. Equal means and the nonnegative hinges give convex order. The [common-prime recurrence](../LATE-PRIMES.md) preserves every strict interior comparison after any finite common extension by primes exceeding $p$. The 152 comparisons here extend the earlier 124 at the 15 prime insertions from 7 through 61. At $p=101$, the old and new periods have 59,628,739,583,122,148,490,028,428 and 8,848,077,554,800,024,014,141,798,752 empty starts, respectively. The new period has 232,862,364,358,497,360,900,063,316,880,507,363,070 starts.

The [grouped R5 table](../../diagonal.csv) contains 158 exact tests through $X=101$. All 97 previously computed rows agree. Nine of the 61 added rows satisfy $P_x E_X(X)<P_X$, all at $k=2$ and $17\le x\le25$, with $X=4x$. The other 52 fail. The unrestricted Erdős bound requires this inequality eventually for each fixed $k$.

## Counting subsets by diameter

Fix a positive old modulus $N$, a prime $p\nmid N$, and an order $j\ge1$. Translate each $j$-element set of sites so that its minimum is 0. For a resulting shape $S$ let $d=\max S$, and let $\nu_r(S)$ count its distinct residues modulo $r$. The number of shifts preserving all of $S$ in the old period is
$$
C_N(S)=N\prod_{\substack{r\mid N\\r\ {\rm prime}}}(1-\nu_r(S)/r).
$$
This is the Chinese remainder theorem applied to the allowed shifts at each prime. The factor $N$ also handles prime powers.

In a length-$h$ window the normalized shape occurs in $h-d$ translations if $d<h$. Consequently one obtains the unnormalized binomial moment by summing $(h-d)C_N(S)$ over those shapes. For an insertion at $p$, a shape with $d<p$ has $p-j$ permitted shifts at the new prime. If $M_j=\mathbb E\binom Kj$, the exact difference for the two experiments is
$$
pN\,\Delta M_j=\sum_{\substack{\min S=0,\ |S|=j\\ d=\max S<p}}
   \bigl(jd-(j-1)p\bigr) C_N(S).
$$
Indeed, its weight at the new length is $(p-j)(p-d)$ and its weight in the old length, scaled to the same denominator, is $p(p-1-d)$. At $j=2$ this recovers the pair-distance formula $2d-p$. At every order it gives the data used in the [criterion for eventual convex order](../EVENTUAL-EMPTY.md).

## Exact arithmetic and reproduction

The [C enumerator](normalized_spans.c) counts shapes once at the 47-primorial, grouped by cardinality and diameter. It fixes the allowed choices of a forbidden class modulo 2, 3, 5 and 7 for a shape containing 0. There are $1\cdot2\cdot4\cdot6=48$ choices. It then enumerates subsets of the remaining even offsets through 100. For each prime from 11 through 47 it records how many residue classes the chosen sites occupy. The product of the remaining choices is precisely the contribution for that shape and initial choice.

Two even offsets of difference at most 100 cannot be congruent modulo a prime above 50 unless they coincide. Each prime $47<r\le x$ therefore multiplies the contribution of a size-$j$ shape by $r-j$, since the next prime after 47 is 53. The per-shape small-prime product is less than $2^{52}$, and even the bound $48\cdot2^{50}\cdot2^{52}$ for any accumulated cell fits in unsigned 128-bit arithmetic. The [Python stage](from_spans.py) uses arbitrary-precision integers for the larger moduli and the binomial inversion. Some binomial totals at 101 need 139 bits. The two stored files record the [complete positive bins](diagonal-occupancy.csv) and [all prime-step hinge and moment differences](prime-steps.csv). In the latter, an index $t$ denotes threshold $t$ for the hinge column and degree $t$ for the binomial-moment column. Both differences are scaled by $P_p$.

Run from this directory on a compiler supporting unsigned 128-bit integers. The temporary directory holds the intermediate small-prime table. The reconstruction also checks every historical bin at the 20 overlapping cutoffs from 47 through 66 and the exact mean at every computed cutoff.

~~~sh
out=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror -pedantic normalized_spans.c -o "$out/spans"
"$out/spans" > "$out/spans.csv"
python3 -I from_spans.py ../diagonal-occupancy.csv histograms < "$out/spans.csv" | cmp - diagonal-occupancy.csv
python3 -I from_spans.py ../diagonal-occupancy.csv steps < "$out/spans.csv" | cmp - prime-steps.csv
python3 -I ../../diagonal.py | cmp - ../../diagonal.csv
~~~

The independent [wheel enumerator](wheel_subsets.cpp) starts with each entire window as it occurs in every phase of the 30- or 210-wheel. It counts subsets of those sites in two halves, then the [table verifier](verify_table.py) applies the remaining primes and reconstructs the bins. Its output matches all 743 entries byte for byte, with SHA-256 `5cf3f0e0bacdc64ffb042c3586b8c7339bb54e8141201d8751906ec7f2576e62`. As an additional check, the two wheel sizes give identical histograms at all eight new prime insertions. The [low-order checker](check_span_moments.py) evaluates the diameter formula directly, comparing 1,269 moment changes with full-period gcd enumeration at small general moduli, 45 with historical primorial distributions, and 24 with the new moment table.

~~~sh
c++ -std=c++20 -O3 wheel_subsets.cpp -o "$out/wheel"
python3 -I verify_table.py "$out/wheel" diagonal-occupancy.csv --output "$out/independent.csv"
cmp "$out/independent.csv" diagonal-occupancy.csv
python3 -I check_span_moments.py
~~~

For all 27 passing R5 tests, exact polynomial upper bounds and competing integer histograms give the minimum number of supplied moments needed to force the inequality. [Minimum moment orders and verifiable certificates](MOMENT-DEPTH.md)
