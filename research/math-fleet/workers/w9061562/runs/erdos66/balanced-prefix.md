# A common finite witness for the representation band and the prefix-mass constraint

For the exact fractional weight of the registered H2, choose a=1/sqrt(π log 2) and p_i=a sqrt((1+log(i+1))/(i+1)). Its asymptotic ordered convolution coefficient is 1/log 2. One binary prefix satisfies **both** the following conditions for all n from 0 through 32767:

* |r_A(n)−floor(log₂(n+1))|≤ceil(2 sqrt(floor(log₂(n+1))))+4.
* |Σ_{i≤n}(1_A(i)−p_i)|≤0.998548, in particular strictly less than one.

[The certificate](balanced-prefix.json) has 746 distinct summands. The first inequality is tight on the lower side 84 times and on the upper side 196 times. The [independent verifier](verify_balanced_prefix.js) counts every ordered pair. For the second inequality it encloses all 32768 square roots and cumulative masses in outward-rounded integer intervals. Its exact upper bound on the maximum absolute discrepancy is 998547131525/1000000000000.

The verifier uses the series log((1+z)/(1−z))=2Σ z^(2j+1)/(2j+1) after binary range reduction, where 0≤z≤1/3. After the term z^29 the remaining absolute error is at most (9/4)3^(−31). It encloses π using Machin's identity and alternating arctangent remainders. Exact integer square roots then enclose p_i. Floating-point initial choices in the preceding search are irrelevant to this verification. Run `node verify_balanced_prefix.js` from this directory.

The search used one selected index per interval between consecutive integer crossings of cumulative fractional mass; swaps within those intervals preserved the small prefix discrepancy. The separate 65,634 example in [wider-band-prefix.md](wider-band-prefix.md) certifies the larger raw count horizon. Here the certified prefix bound concerns the *same set* as the raw count bound. Neither finite calculation implies the pointwise asymptotic or establishes all-horizon H2.
