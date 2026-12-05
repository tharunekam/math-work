# Certified finite totient-ratio windows

For each centre (3/4) and (5/8), the two columns in each JSON record bound the mass of [centre − h, centre) and [centre, centre + h), divided by h. The finite law independently multiplies by (p−1)/p with probability 1/p for every prime p up to P. Each endpoint of each reported enclosure is an exact rational number.

The 17/30 transcript covers dyadic h = 2^(−k) for k = 6 through 19 with a grid of denominator 2^25. The 30/43 transcript covers k = 6 through 18 with denominator 2^23. The first grid's integer masses were preserved from its completed run and the final rational endpoints were then recomputed from those masses. The second transcript was generated in a single successful run. The largest cutoffs include 271 and 786 primes, respectively.

## Error bounds

Round each marked factor to the nearest grid point after multiplication. A single mark introduces at most half a grid cell of displacement, and subsequent exact multiplications contract displacement. Paths with at most 16 marks stay within eight cells. The integer kernel shrinks and expands each half-open interval by nine cells. Ratios only decrease, so states below the sink cannot return. The kernel verifies the smallest expanded lower endpoint is above the sink. The coupling still bounds exact paths crossing the sink by using the corresponding rounded path and this gap.

Split the integer mass at each occupied cell into floor(weight/p) for the marked branch and the remainder. With an explicit absorbing state for lost mass, each rounded transition costs at most one integer unit per original cell in total variation. The accumulated variation is bounded by prime_count (N+1) / 2^62. A separate exact Poisson-binomial recurrence counts paths with more than 16 marks and rounds their total probability upward to a multiple of 2^(−80). The driver includes both errors before dividing by h.

## Replay

Use Python 3.12 and a C++17 compiler. These runs used Python 3.12.16 and Debian c++ 14.2.0. From this directory run

```sh
python3 window-enclosure.py 25 6 19 17 30 > replay-17-30.jsonl
python3 window-enclosure.py 23 6 18 30 43 > replay-30-43.jsonl
python3 window-enclosure-independent-check.py window-enclosure-17-30.jsonl --max-k 13
python3 window-enclosure-independent-check.py window-enclosure-30-43.jsonl --max-k 10
```

The independent rational meet-in-the-middle calculation enclosed all four half-windows on every tested row, 32 checks for the first exponent and 20 for the second. Its two stdout logs are included. Further independent review verified the cutoff, tail and variation arithmetic on all 27 rows and replayed small raw grid transitions with two buffers. The bounds describe 108 finite half-windows. They leave open whether either density has a limit and whether any point has a strictly positive finite derivative.
