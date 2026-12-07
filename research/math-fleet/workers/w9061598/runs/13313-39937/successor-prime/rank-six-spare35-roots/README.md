# Exact modular exclusions before integer-root enclosure

The rank-six spare-factor equation is `C = r^a (2 H r^b - 1)` with a positive odd, r prime and greater than 2^51. The direct b=0 case still tests each eligible 2H-1 against C. For b>0 put e=a+b. Every solution has 1≤a<e≤60. For each of 32 odd primes p up to 149, r is a unit modulo p and the equation forces

`H ≡ (C + x^a) / (2 x^e) mod p`, with `x ≡ r mod p`.

For each residue of H and each e, the table identifies all odd a obtained from every nonzero x. A solution must retain the same a at every p. An empty intersection rules out every possible r for that H,e. The surviving entries use the earlier exact integer-root enclosure. In fact (r−1)^e ≤ C/(2H) < r^e, since a≤e−1. Thus every possible r is the floor of the e-th root plus one. The implementation verifies each computed root by exact inequalities before testing the 39,936 progression and dividing C.

The tables were cross-checked on 11,160 entries by direct evaluation of the polynomial congruence. Thirty-six constructed positive examples retained their planted exponent. The first 10,000 H for tip product one gave 126,542 potential roots; 126,541 had an empty exponent intersection, and the remaining case received the exact root enclosure. The unfiltered implementation independently enclosed all 126,542. Both paths reported the same 5,012 direct divisibility checks and zero divisors. Run `node filter.cjs test` for the controls, or supply a decimal tip product instead.
