# Level 18 in the repeated-53 branch

For `e = 2^18 t` with t odd, put `A = 53^(2^18)`. Each odd prime dividing A+1 divides 53^e+1. If 3 divides t, the same holds for any prime dividing A²−A+1 because (A+1)(A²−A+1) = A³+1. The two sets of odd prime divisors are disjoint. Their possible common divisor divides 3, and A ≡ 1 modulo 3.

For an odd prime q dividing A+1, the order of 53 modulo q divides 2^19 and does not divide 2^18, so it equals 2^19. For q dividing A²−A+1, the order divides 3·2^19. It does not divide 3·2^18 because A³ ≡ −1 modulo q, and it does not divide 2^19 since A cannot be ±1 modulo q. Thus the order is 3·2^19. In both cases q = 1+2^19 j, and the second case requires 3 dividing j.

## Finite computation

No positive index j through 1,500,000,000 produced either congruence. This rules out odd prime divisors up to **786,432,000,000,001** in these two factors by exhaustive arithmetic search. It leaves open larger divisors and the uniform upper bound on the exponent of 2 in a unitary perfect number.

The segmented sieve drops an index only when a known odd prime at most 65535 divides q. Every q considered exceeds 65535, so a dropped q is composite. For every surviving index the program computes A modulo q using 18 squarings and unsigned 128-bit intermediate products. It tests A ≡ −1 and, in the second case, A³ ≡ −1 with A ≢ −1. The prime-order argument excludes second-case prime candidates for j not divisible by 3. The program also tests surviving composites, which cannot cause it to miss a prime. No factorization or probable-prime assumption enters the exclusions.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror scan.cpp -o scan
./scan 1 4194304
./scan 4194305 1073741824
./scan 1073741825 1500000000
```

The three commands and positive controls are recorded in [the computational receipt](receipt.json). A separate progression sieve checked every prime candidate in the last interval, including 12,484,932 primes in the second progression. The earlier W154 search used j ≤ 350,000. A direct extension should start at 1,500,000,001. A proof of the registered level-18 bound still requires a contradiction or bound valid for all surviving cases.
