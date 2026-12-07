# A common finite witness for the representation band and the prefix-mass constraint

For the exact fractional weight of the registered H2, choose a=1/sqrt(π log 2) and p_i=a sqrt((1+log(i+1))/(i+1)). Its asymptotic ordered convolution coefficient is 1/log 2. One binary prefix satisfies **both** the following conditions for all n from 0 through 32891:

* |r_A(n)−floor(log₂(n+1))|≤ceil(2 sqrt(floor(log₂(n+1))))+4.
* |Σ_{i≤n}(1_A(i)−p_i)|≤0.998548, in particular strictly less than one.

[The certificate](balanced-prefix.json) has 748 distinct summands. The first inequality is tight on the lower side 84 times and on the upper side 196 times. The [independent verifier](verify_balanced_prefix.js) counts every ordered pair. For the second inequality it encloses all 32892 square roots and cumulative masses in outward-rounded integer intervals. Its exact upper bound on the maximum absolute discrepancy is 998547131525/1000000000000.

The verifier uses the series log((1+z)/(1−z))=2Σ z^(2j+1)/(2j+1) after binary range reduction, where 0≤z≤1/3. After the term z^29 the remaining absolute error is at most (9/4)3^(−31). It encloses π using Machin's identity and alternating arctangent remainders. Exact integer square roots then enclose p_i. Floating-point initial choices in the preceding search are irrelevant to this verification. Run `node verify_balanced_prefix.js` from this directory.

For the actual centered residual e_i=1_A(i)−p_i, the same set also satisfies the following finite pointwise estimate, independently of the raw band:

    |(e*e)(n)| ≤ 3.478756√(1+floor(log₂(n+1)))     (0≤n≤32891).

Over the entire horizon, the minimum lies in [−12.845157,−12.845156] and the maximum in [13.184956,13.184957]. The extremal witnesses for the interval bounds are n=29725 and n=16594. This calculation directly measures the nonlinear error in H2. The verifier first encloses every p_i to integer precision. It then packs shifted nonnegative residual coefficients into fixed-width hexadecimal digits and squares the resulting integer. The digit base exceeds (N+1) times the maximum shifted coefficient squared, so there is no carry between polynomial coefficients. Removing the constant shift recovers the exact signed approximate convolution. The absolute uncertainty at target n is bounded by twice the sum of the first n+1 input interval widths in unscaled units, since every residual has magnitude at most one. Rechecking by ordinary integer dot products supplies an independent test of the packing convention.

The first 32,767 prefix is extended by selecting 32,806 and 32,886. If all choices through 32,767 are fixed, 32,891 is the **exact maximum** for the combined constraints: the old summands alone already supply 28 ordered representations of 32,892, where the upper bound is 27. Adding summands cannot decrease this count. The optional obstruction field in the certificate is independently verified from just the frozen summands.

The search used one selected index per interval between consecutive integer crossings of cumulative fractional mass; swaps within those intervals preserved the small prefix discrepancy. The separate 65,634 example in [wider-band-prefix.md](wider-band-prefix.md) certifies the larger raw count horizon. Here the certified prefix bound concerns the *same set* as the raw count bound. Neither finite calculation implies the pointwise asymptotic or establishes all-horizon H2.
