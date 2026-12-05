# Group lifting for the odd primes through 2000

Fix one target residue per prime in a removed group and a pair of indices surviving all retained primes. Let L be the least common multiple of 6 and the periods of the retained primes. Replacing the base pair (s,t) by (s+Lx,t+Ly), with x and y nonnegative, preserves its two index classes modulo 6 and its Fibonacci residues at every retained prime.

For an added prime p of period T, put g=gcd(T,L) and d=T/g. As x runs modulo d, s+Lx permutes all d indices congruent to s modulo g within one period. The same holds independently for y and t. Take K equal to the least common multiple of the d across the group. On the K-by-K grid of (x,y), each pair of projected indices for p occurs exactly (K/d)² times. If at most m index pairs in any such product of cosets attain one Fibonacci shift residue, the p-forbidden fraction is at most m/d². Summing these fractions bounds the union even when the different prime projections are dependent. When the sum is strictly smaller than 1, some lift survives them all. Applying this implication in reverse removal order restores every group. No coprimality of the d across primes is needed.

The independent replay computes each Pisano period by testing divisors with fast doubling. It independently checks the proposed full-period bound at the Fibonacci initial state before searching its divisors. The coarse cap is d times the largest multiplicity of a linear Fibonacci value in any coset. For every row whose recorded cap is smaller, the replay builds sorted, multiplicity-preserving histograms of linear and squared Fibonacci values for each coset. It then convolves every distinct histogram pair cyclically modulo p and takes its greatest coefficient. This verification uses Python's standard library.

The replay of refined.json, SHA-256 64dba0cda2e803fcd48ff414294506ac7975ffe2b76044533d1fd88460685ce4, checked all 302 odd primes. The 80 groups remove 251 primes and leave exactly the recorded 51. All 56 exact maxima equal their recorded caps. Group 6 has the tightest inequality, with cost 28217/28561 and slack 344/28561.

The edge test checks all 5,796 combinations of base and target residues for the group {7,23} on its 64-position lift grid. Both primes have projected period 8. For base (7,7), targets 6 modulo 7 and 22 modulo 23 hit 16 and 4 points respectively, with no overlap. The union occupies 20 points, whereas a product-of-independent-fractions estimate would predict 19. The certificate's union bound remains valid. A separate equality case starts from the p=7 target 0 with base (2,2) and stride 48. The additional p=3 target 2 hits every lift: its cost is exactly one. This demonstrates the reason for strict inequality.

From the workspace root run:

```sh
python3 research/audit2000/independent_peel.py research/b2000/refined.json
python3 research/audit2000/check_lift_edges.py
```
