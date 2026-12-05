# Four prime factors already in eight squared-index choices

For every even z≥974172 with z≢1 (mod 3), consider z−F_t² at the eight indices
```
t = 2,4,5,8,10,11,13,16.
```
All eight residuals are positive odd integers at least three. At least four distinct primes are needed to hit them, and their least prime factors therefore take at least four distinct values. This improves the general 18-index test for this case. The threshold is just F_16²+3, and the specific eight squared shifts are 1,9,25,441,3025,7921,54289,974169.

To verify the universal lower bound suppose three distinct primes cover all eight residuals and group the indices by any of their covering primes. For each group compute the gcd of all differences from its first shift. Remove powers of 2. If that shift is 1 modulo 3, remove powers of 3 as well because z is not 1 modulo 3. Any covering prime for the group must divide the resulting number. A zero records a singleton and imposes no restriction. Among all 1094 partitions into at most three nonempty groups, 1092 have at least one resulting value equal to one. The remaining two give the multisets {5,55,125} and {7,7,27}. They respectively require choosing 5 or 7 twice. Both contradict distinctness. This proves the bound for every z, with no restriction on the prime sizes. The certificate and independent Python replay enumerate these finite partitions directly.

In A154258 choose an ordinary index s with F_s≡n (mod 2) and F_s≢n−1 (mod 3), keeping n−F_s≥974172. Substituting z=n−F_s gives four distinct least factors on this single fixed row, using only t≤16. Such s occupy at least 5 of every 24 ordinary indices for even n and 10 for odd n; the proof is the mod-8 Fibonacci period at modulus 3 and the independent mod-3 period at modulus 2.
