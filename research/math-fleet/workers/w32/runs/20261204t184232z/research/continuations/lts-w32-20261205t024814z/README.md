# Three-block sparse Gaussian mask experiment (generation 3)

The deterministic search uses a finite physical box, not a full CRT period. For each positive squared norm s, define w(s) as the product of the distinct tagged primes dividing s. An edge is allowed only if w(s) ≥ d. The heuristic greedily grows common-neighbor sets and then chooses opposite points by actual new squared-distance counts. Seven scopes were searched; this is not an exhaustive extremal search.

The strongest small witness with all three blocks necessary and no common tagged prime has six points per color and four distinct squared cross norms: 65, 101, 109, 145. The blocks are {5,13}, {29,37}, {101,109}; d=65. Every one of the 36 pairs satisfies the condition. Removing block 1 invalidates norm 65, removing block 2 invalidates norm 145, and removing block 3 invalidates norm 101. The gcd of the actual spectrum is 1. The represented scalar cover through the actual maximum 145 is {65,101,109,130,145}, so the actual palette omits 130. The CRT period 767822705 is far beyond the physical side 20.

Independent Python recount of all 36 pairs (row order and column order as in the saved JSON):
```
101 145 101 65 101 101
145 145 145 101 109 101
109 101 101 65 65 65
145 145 101 109 101 145
145 101 101 101 65 101
101 109 65 65 65 101
```
The two colors are distinct internally and disjoint. Squaring is injective on positive distances, hence the actual real palette has exactly four values. The finite Lean candidate uses the existing integer-cross-palette transfer and kernel reduction with decide, with no native-decide shortcut. The companion source is staged in the aggregate, not verified until the new checker receipt arrives.

The larger sampled configurations do not exhibit a convincing reduction in the normalized balanced count: at threshold 13 the 14-point witness has 36 values. Thus the small example is a finite existence result only, not an asymptotic construction. No historical novelty or root acceptance claimed. A scale lift must separately bound every mixed contribution; the scalar-cover condition is not enough. The exact root remains open.
