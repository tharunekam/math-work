# Sharp input thresholds for residuals coprime to 9,699,690

For every integer n≥421 there are **at least six distinct** residuals r=n−F_s−F_t²≥3 that are coprime to 2·3·5·7·11·13·17·19, with eligible indices s,t≥2. At n=420 the only qualifying shifts are 11,67,169,313, giving four qualifying residuals. The bound 421 is sharp for the five- and six-residual statements. Thus every input in the registered n>450 tail has at least six 19-rough residuals.

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| First n from which every integer has k residuals | 25 | 32 | 61 | 61 | 421 | 421 | 571 | 1,071 | 1,071 | 2,499 |
| Least sufficient fixed shift bound over all residue classes | 313 | 454 | 779 | 1,156 | 1,622 | 3,030 | 4,245 | 5,337 | 6,934 | 8,065 |

For the second row, eligibility and coprimality are required, without a residual size restriction. Every class modulo 9,699,690 has at least k distinct witnesses among the eligible shifts ≤T, and at least one class has fewer among the shifts <T. Adding the positivity requirement r≥3, the same k witnesses work whenever n≥T+3. All n from 5 through T+2 can then be checked directly. The last failing input and its complete list of qualifying shifts appear in conductors.json.

The direct computation scans distinct eligible shifts in increasing order and updates the full modulus. The independent certificate verifier prunes a Chinese remainder tree. For a surviving list A and an unassigned prime q, no choice of n mod q removes more than the largest residue fiber of A mod q. If |A| minus the sum of the remaining largest fibers is at least k, every completion succeeds. Otherwise branch on every residue of the next prime until all assignments have been certified or the failing classes recovered. For T=3,030 and k=6, only 631 nodes are required to certify all 9,699,690 assignments. The full cutoff obliges r to have no divisor below floor(sqrt n), and primes above 19 can still divide these surviving residuals.

Related results on this branch give large multiplicities through 97 at higher input thresholds. The table here concerns the sharp thresholds for the wheel through 19.
