# An unrestricted large-prime and coefficient requirement for two unimodular families

Suppose two primitive unimodular forms provide an Erdős 203 prime-divisor cover, assisted by the standard algebraic grids and with no bound on the primes. Then **at least one of the two forms requires 375 distinct prime suppliers exceeding 90 million, and that same form has coefficient height at least 3,834**. Here the height is the maximum of the absolute values of the two coefficients of the form. Arbitrary finite translated singleton exceptions per odd prime and one translated singleton mod 4 are also allowed.

Choose the allocation of exceptional moduli exactly as in `two-rank-plane-hybrid.md`. The bounded prime suppliers leave positive conditional deficits δ₁ and δ₂ in the two scalar spaces. If both scalar spaces still contain gaps after the addition of all larger primes, the pair of gaps is simultaneously realizable by unimodularity and the cover fails. Consequently at least one of these two conditional deficits must be filled completely by the larger prime suppliers.

The previously certified `rank-one-plane-cutoff.json` proves all primes p>90,000,000 have joint order e>20,000. For a scalar assigned odd exceptional primes S, define its effective denominator
`D(e)=e·∏_{q|e,q∈S}(q−1)/q`;
if the scalar also handles the Sophie cell and e is even, multiply this by 3/4. A row contributes at most 1/D(e) conditionally. The file records the exact fourfold minimum of D(e) over all e>20,000 for every designation of the four small moduli, both including and excluding the entire set of primes q≥11.

To see why a finite scan suffices, observe that D(e)≥φ(e). Each prime power factor contributes at least 1 to φ(e)^2/e except for 2 to exponent 1, which contributes 1/2. Thus φ(e)≥sqrt(e/2). All tabulated denominator minima are at most 20,001. For e>2·20,001² the square-root bound suffices. Up to that cutoff, e has at most nine distinct prime factors, since the product of the first ten primes exceeds the cutoff. Its totient fraction is at least the product of (1−1/q) over the first nine primes, which already gives φ(e)>20,001 when e≥200,000. Scanning 20,001≤e≤200,000 therefore gives every exact minimum.

For each projected first direction and each feasible allocation, compute the least integer number of large primes needed in each individual scalar by rounding D_min·δ upward, then take the smaller count because either scalar could be completed. Maximize that guarantee over allocations and minimize over first directions. The minimum is 375. At the least favorable direction the chosen mask is 13. The second scalar has deficit at least 20,963,935,872/618,475,290,624 and effective denominator at least 11,040. Its requirement rounds up to 375. In that same allocation the first scalar's requirement is larger.

All the large suppliers in the completed scalar divide the same nonzero cross-multiplied integer associated to 2^B=3^A mod p. Its absolute value is at most 6^height, giving the stated height lower bound by exact integer comparison.

```bash
node rank_one_plane_cutoff.mjs
node two_rank_unrestricted_height.mjs
```

The first command verifies the prerequisite order cutoff. The second independently rebuilds the prime projections, the conditional denominator minima, all scalar count guarantees and the coefficient height.
