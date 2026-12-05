# Empty intervals in complete primorial periods through 31

For P equal to the product of all primes up to x, let E_x(h) count the starts b modulo P for which every integer in [b+1,b+h] has a common prime factor with P. At x=31 the complete period has 200,560,490,130 starts. Exactly two starts give an empty interval of length 57, and none give length 58. At shorter lengths, E_31(39)=300,004 and E_31(53)=130. The histogram, its verification, and the evaluations of the R5 frequency criterion are the deliverables here. Hagedorn's Table 1 already gives the primorial Jacobsthal values h(9)=40, h(10)=46 and h(11)=58. [Hagedorn, *Computation of Jacobsthal’s function h(n) for n < 50*, Table 1](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf#page=2)

## Counting starts

List the positive spacings between consecutive units in cyclic order modulo P, including the spacing from the last unit to the first unit in the next period. Let N_x(g) count spacings of length g. Between units u and u+g there are exactly max(g−h,0) consecutive choices for b whose interval (b,b+h] misses both endpoints and every other unit. Assigning each start to the most recent unit therefore gives

$$
E_x(h)=\sum_g N_x(g)(g-h)_+,\qquad
E_x(h)-E_x(h+1)=\sum_{g>h}N_x(g).
$$

The second forward difference at h equals N_x(h+1). The checks verify every one of these identities, the gap count φ(P), the sum of gap lengths P, E_x(0)=P, E_x(1)=P−φ(P), and the two endpoints E_x(g_max−1)=N_x(g_max) and E_x(g_max)=0. The mean spacing is P/φ(P).

| x | P | φ(P) | Mean spacing | Largest spacing | Its multiplicity |
|---:|---:|---:|---:|---:|---:|
| 17 | 510,510 | 92,160 | 17,017/3,072 | 26 | 2 |
| 19 | 9,699,690 | 1,658,880 | 323,323/55,296 | 34 | 2 |
| 23 | 223,092,870 | 36,495,360 | 676,039/110,592 | 40 | 12 |
| 29 | 6,469,693,230 | 1,021,870,080 | 2,800,733/442,368 | 46 | 2 |
| 31 | 200,560,490,130 | 30,656,102,400 | 86,822,723/13,271,040 | 58 | 2 |

## Reconstructing the full period through 31

The gap cycle construction is part of the existing literature on the sieve of Eratosthenes. Holt and Rudd describe the recursion on cycles of gaps. Holt develops its extension to consecutive configurations of gaps, called constellations. The computation uses just the one-, two- and three-gap sums needed at these cutoffs. [Holt and Rudd, *Eratosthenes sieve and the gaps between primes*](https://arxiv.org/abs/1408.6002) · [Holt, *Constellations of gaps in Eratosthenes sieve*](https://arxiv.org/abs/1503.00231)

Let N_r(t) count starting units whose r consecutive old gaps add to t. Adding the new prime p makes p copies of the old period. Each old unit is deleted in precisely one copy, because the old period is invertible modulo p. Two specified old units are deleted in the same copy exactly when their difference is divisible by p. This criterion applies across the cyclic join as well, using the actual distance between lifted units.

When no one-gap length is divisible by p, a given old gap survives in p−2 copies, and deletion of its left endpoint creates the sum of the two neighboring gaps there. Hence

$$N'_1(t)=(p-2)N_1(t)+N_2(t).$$

If no old one- **or** two-gap length is divisible by p, the three endpoints of each old two-gap interval have three distinct residues. It survives intact in p−3 copies. A new two-gap interval spanning three old gaps occurs in exactly two copies, obtained by deleting either interior vertex. The two endpoints of the longer interval can coincide modulo p without affecting those two choices. A new two-gap interval cannot span four or more old gaps, because that would require two deleted vertices with at most two old gaps between them. Thus

$$N'_2(t)=(p-3)N_2(t)+2N_3(t).$$

The implementation tests divisibility of **all** measured one- and two-gap lengths each time it applies these formulas. In the 23 wheel all such lengths are positive and even, and their maxima are 40 and 46. Neither can be a multiple of 29. The 29 wheel has maximum single gap 46, so none of its gaps is a multiple of 31 either. Taking the two-gap projection at 29 before the final one-gap step gives the exact histogram for all 200,560,490,130 phases. This yields a separate check on the endpoint of the weighted certificate for Y(31)=57.

Python enumerates the cycles up to 19 directly and the entire 23 cycle in 23 consecutive blocks. It carries the last three units into each new block. A separate C++ program directly enumerates all 1,021,870,080 units of the 29 wheel by testing odd residues in 64-bit groups; it uses no histogram recurrence. The native scan records both the single-gap and the adjacent-gap-sum histogram at 13, 17, 19, 23 and 29. An additional small-period check tests empty windows directly using gcd up to 13.

## Short frequencies for R5

For h=floor(α x log x), the table gives h, E_x(h), and the observed rate −log(E_x(h)/P)/x. Natural logarithms are used. An infinite rate means the integer length already exceeds the longest run in that finite wheel.

| α | x=23: h, count, rate | x=29: h, count, rate | x=31: h, count, rate |
|---:|---:|---:|---:|
| 1/32 | 2, 150,102,150, .01723 | 3, 3,618,791,715, .02003 | 3, 114,818,735,955, .01799 |
| 1/16 | 4, 93,015,780, .03804 | 6, 1,626,725,100, .04761 | 6, 53,983,193,880, .04234 |
| 1/8 | 9, 23,488,600, .09787 | 12, 281,727,320, .10807 | 13, 8,296,854,538, .10275 |
| 1/4 | 18, 920,336, .23872 | 24, 3,361,360, .26078 | 26, 92,937,024, .24764 |
| 3/8 | 27, 14,584, .41893 | 36, 8,744, .46601 | 39, 300,004, .43267 |
| 7/16 | 31, 1,068, .53259 | 42, 32, .65947 | 46, 5,544, .56142 |
| 1/2 | 36, 52, .66399 | 48, 0, ∞ | 53, 130, .68248 |

The rate at α=1/2 is infinite at 29 and finite at 31. A single zero at a finite cutoff cannot establish eventual absence. At α=1/4 the three observed rates are .23872, .26078 and .24764. These values give reproducible finite benchmarks for estimates of E_x(h); they leave the proposed uniform asymptotic upper rate unresolved.

The separate integer test evaluates h=floor(x floor(log₂x)/(8k(j+2))) and the exact inequality 2^x E_x(h)^(2^j) ≤ P^(2^j) at all 30 integer cutoffs 2≤x≤31, k in {2,3,4}, and 0≤j≤4. None of these 450 entries passes. At x=31 and k=2, for example, the five h values are 3, 2, 1, 1 and 1. The proposed criterion quantifies eventual validity for each k and permits j outside this grid. These finite failures are consistent with that formulation.

## Exact tests for the diagonal R5 reduction

The [diagonal table](diagonal.csv) evaluates the separate R5 inequality $P_x E_X(X)<P_X$ with $X=x2^{\lfloor(\log_2 x)/k\rfloor}$. It covers every positive integer $x$ and every $k\ge2$ for which $X<37$. The counts from the 31-primorial still apply at cutoffs 32 through 36. Rows group the consecutive values of $k$ giving the same $X$. There are 51 distinct comparisons, of which 17 satisfy the strict inequality. For $x=10$ and either $k=2$ or $k=3$, one gets $X=20$ and $210\cdot11{,}444<9{,}699{,}690$. At $x=13$ with the same values of $k$, one gets $X=26$ and $30{,}030\cdot22{,}752>223{,}092{,}870$. The mathematical condition concerns eventual validity separately for each fixed $k$. The [integer-only replay](diagonal.py) recomputes the counts both from the spacings and from the empty-window arrays.

## Reproduction and file conventions

The Python replay requires Python 3.11+ and NumPy. To run both algorithms independently, use the following commands from this directory.

~~~sh
c++ -std=c++20 -O3 direct_scan.cpp -o /tmp/w106-primorial-gaps
/tmp/w106-primorial-gaps > /tmp/w106-direct-gaps.csv
python replay.py --direct /tmp/w106-direct-gaps.csv --out /tmp/w106-frequency-replay
python3 -I diagonal.py | diff - diagonal.csv
~~~

- **distribution.json** contains each distinct primorial through 31, including the 1-period base case. The gap histograms map a spacing to its multiplicity. The empty-window arrays use h as the zero-based index and end with two zero entries. Every later entry is also zero. Adjacent sums are recorded through 29 and triple sums through 23.
- **alpha.csv** contains all 270 combinations of individual integer cutoff and rational α in the program's grid. It includes the exact numerator E_x(h) and denominator P, along with rounded decimal fractions and rates. Two decimal precision settings independently check the floor.
- **integer-criterion.csv** contains all 450 integer comparisons with exact counts and pass/fail indicators.
- **direct-gaps.csv** contains the independent whole-period native scans. Its span column counts consecutive gaps.

The [complete gap distributions through 59](through59/README.md) now give exact counts for every window length at the six further prime cutoffs from 37 to 59. The R5 diagonal table includes every scaled argument through 60.
