# At least six first-digit pairs survive the entire regular five-primary tower

For every phase of the even-index grid, and for arbitrary independently prescribed forbidden residues at a finite set of regular five-primary characteristics, the surviving fraction is at least

    945152969694934163780 / 4722366482869645213696 > 1/5.

In particular, at least six of the 25 possible pairs of first digits contain surviving points. After removing any five prescribed first-digit pairs, the absolute surviving mass remains at least 945152969694934163780/2^72 − 1/5. A phase has indices s=2h+12i, t=2g+12j with fixed h,g modulo six. These bounds concern modular avoidance by the shifts F_s+F_t². Existence of an actual prime for every input in A154258 is open.

## Exhaustion of the fourth level

The four possible exact Fibonacci-state periods for the fourth five-primary level are 1250, 2500, 3750 and 7500. For each period D start with gcd(F_D,F_(D+1)−1) and remove all prime powers also present at any maximal proper divisor of D. Every prime with exact period D divides this primitive part. Stripping the fifteen previously identified characteristics leaves the unit twice, then a 62-digit prime and a product of two primes of 47 and 126 digits. Their raw ECPP chains have 7, 3 and 12 steps. The three chains were generated and checked by PARI/GP 2.17.2 on x86-64 and checked again in a fresh GP process with the root matched. The separate affine verifier in this repository checks every elliptic step using integer arithmetic. The calculations fully determine all eighteen characteristics, with counts 4, 3, 6, 5 at the four periods.

At all eighteen fields we exhaust the ordinary and squared Fibonacci values, with multiplicities, for each fixed phase. Weighted addition in the field gives the exact largest fibre. The sum of the eighteen individual phase maxima is 86 among 390625 sites. If each first digit is fixed, the sum of the corresponding maxima is at most 42 among 15625 sites. These are uniform union bounds allowing arbitrary forbidden residues. At the next level we tighten all fourteen previously identified individual fields using 21-bit bins. For a field p, a hit at z must have unreduced sum z or z+p. Summing the two corresponding bin counts gives an upper bound, even if a bin contains unrelated residues. Ordinary and squared values are taken modulo p first. Each numerical stage verifies the claimed exact period against all maximal proper divisors.

## Integer accounting and replay

The existing estimate in `../two-exceptions-five.json` is the starting point. The new calculation removes the former costs of the fifteen individually priced fields and twenty residual slots at order 625, adds the cost for the complete eighteen-prime census, and replaces each of the fourteen known order-3125 costs only when the new upper bound is better. Independent ceilings at scale 2^72 round loss upward. The remaining orders and unknown fifth-level cofactors retain their previous prices.

From this directory run:

    python3 check.py
    node five-full625.mjs fields.json > full625.json
    c++ -O3 -std=c++17 -Wall -Wextra -Werror five-high-3125.cpp -o /tmp/a154258-five-high
    /tmp/a154258-five-high < prime3125.txt > prime3125-results.txt
    python3 account.py

The exact gain over the one-fifth threshold, in units of 1/(5·2^72), is 3398365605025605204.
