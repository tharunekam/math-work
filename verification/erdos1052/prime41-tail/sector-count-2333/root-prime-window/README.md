# Prime representatives of two unanchored binary sectors

Suppose there are two distinct unanchored sectors from prime indices $r\ge 5$ of the binary exponent. Select one prime root from each nonempty seed list. The roots are distinct and outside the ten forced primes. For each root $q$, five has been removed and $4^r\equiv -1\pmod q$. The order of 2 modulo $q$ divides $4r$ and does not divide $2r$. Its only possibilities are 4 and $4r$. Order 4 would force $q=5$. Hence $4r\mid q-1$.

Let $N=6691529472590135427072$ be the product of the ten successors and $D=3345949293974507428845$ the product of the ten primes. Retaining only those primes and the representatives $p,q$ in the strict ordinary Euler balance gives

$$
 N(p+1)(q+1)<2Dpq.
$$

Each retained factor $(p+1)/p$ decreases as $p$ increases. Thus, among admissible distinct representatives with a fixed upper limit, the two largest give the smallest left-to-right ratio. To test the whole interval it suffices to test that pair. The order restriction makes the enumeration finite. If $q\le Q$, then $r\le (Q-1)/4$.

| Conditions on the index | Largest representative is at least | Last excluded pair of primes | First pair satisfying just the Euler inequality |
| --- | ---: | --- | --- |
| Any prime index at least 5 | 36,389 | 35,573 and 36,269 | 36,269 and 36,389 |
| Prime index congruent to 1 or 3 modulo 8 | 36,389 | 35,437 and 36,269 | 36,269 and 36,389 |
| Additionally every eligible prime index is at least 1,979 | 36,749 | 35,437 and 36,269 | 36,269 and 36,749 |

Three distinct eligible prime indices yield at least two unanchored labels by the previously kernel-checked sector count. The last row additionally uses the separate index lower bound as a hypothesis. Each passing pair is a witness for the finite numerical relaxation. Constructing a unitary perfect number and bounding its binary exponent remain open.

Two independent exact integer enumerations agreed. One factored $(q-1)/4$ for each prime $q$, and the other enumerated prime indices and tested $q=1+4rt$. They checked primality, modular powers and both signed cross-products. The Python replay implements both enumerations. The numerical thresholds have no Lean verdict. The distinct proposed Lean joint-support result is under [native verification](https://github.com/tharunekam/math-work/actions/runs/48210221482).

For odd indices without a primality assumption, the simpler pair sieve gives a largest root at least 36,277. If 3 does not divide the half-exponent $u$, the lower bound rises to 36,293. The only eligible prime below 36,293 and at least 36,277 is 36,277 itself. Modulo that prime, $4^{6046}=8282$, and 8282 has order three. If $4^u=-1$, then $8282^u=(4^{2u})^{3023}=1$, forcing 3 to divide $u$.
