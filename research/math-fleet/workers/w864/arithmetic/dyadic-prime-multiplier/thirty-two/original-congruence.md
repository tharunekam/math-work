# Original Fermat test for every prime ℓ≤100,000,000 at k=32ℓ

For every odd prime ℓ≤100,000,000 the integer N=(32ℓ)⁴+1 either fails the original congruence or is provably prime. This reaches k=3,200,000,000 on this family. The calculations covered 5,761,454 odd primes. Exactly 5,399,063 gave 3^(N−1) differing from one modulo N. All 362,391 passes were prime: four by trial division and 362,387 by the following order certificate.

For ℓ>32 put E=N−1=2²⁰ℓ⁴. If a^E=1 modulo N and gcd(a^(E/ℓ)−1,N)=1, then every prime divisor p of N has ℓ⁴ dividing the order of a modulo p. Thus p≥ℓ⁴+1>√N, which implies N is prime. Each passing N with ℓ>32 met this condition with a=3. Trial division of the smaller passing N went up to floor(√N)=(32ℓ)². The source runs the original Fermat test directly, independently of the shifted-factor or continued-fraction classification.

Compile with `g++ -O3 -std=c++17 w864-s5-original-search.cpp -lgmpxx -lgmp -o search`. Run `./search 3 1000000`, `./search 1000001 10000000` and `./search 10000001 100000000`. The three adjacent JSON receipts record every classification count. Both unresolved and composite-pass counts must be zero. This is a finite subfamily of the unrestricted original problem.
