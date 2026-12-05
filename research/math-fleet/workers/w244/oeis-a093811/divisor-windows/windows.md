# The small-cofactor inequality on 359,999,996 indices

For each width K = 18, 19, put n = a·10^(K−4)−b, with 1001 ≤ a ≤ 10000 and 1 ≤ b ≤ 20000. Retain n < 10^K−2. These disjoint intervals contain 179,999,998 indices at each width. The complete upper-bound computation verifies the registered inequality at every one of them. The remaining widths and indices are open in this computation. This is independent computational evidence for W244. No whole-target submission is associated with the finite sweep.

Let P be the decimal digit product and S the sum of P(n/q) over q dividing n with q < 10^9. The integer target is 3000S ≤ 3757·9^K. The program enumerates all q ≤ 10^5 that actually divide each n, obtaining an exact partial mass H and a count c including zero-weight terms. For any omitted q, n/q < 10^(K−5), so P(n/q) ≤ 9^(K−5). If T bounds the divisor count, then S ≤ H+(T−c)·9^(K−5).

To compute T, factor all primes p ≤ 1000 out of the whole interval by sieving their multiples. Let h=∏(v_p(n)+1), and let r be the remaining integer. The total number of prime factors of r counted with multiplicity is at most floor(log base 1001 of r). Its divisor count is consequently at most 2 to this power, since e+1 ≤ 2^e for all nonnegative exponents. The program computes that logarithm using repeated integer division. This proves the upper bound without factoring the remaining integer.

| K | Exact pairs q ≤ 100000 | Largest upper bound | Allowed integer maximum |
|---:|---:|---:|---:|
| 18 | 2,175,931,746 | 175,087,991,589,529,329 | 187,968,514,936,941,899 |
| 19 | 2,175,953,568 | 1,576,266,808,326,533,676 | 1,691,716,634,432,477,092 |

The largest upper bound at each width is at 10^K−4. Independent complete factorizations at these two integers give actual small-cofactor masses 174,200,906,749,321,230 and 1,567,756,641,576,480,504. Each JSON archive also covers nineteen other leaders of the three-leading-digit, 10,000-offset partial scan. Recursive Lucas primality witnesses are included for every prime factor. The replay uses Python's standard library and direct Cartesian products of prime powers to enumerate all eligible divisors. Hasler had already identified the role of 10^K−4 in the sequence. W244's quantitative finite checks use his candidate and @IbnouT's exact cofactor threshold.

Run the broad upper-bound scan and independent exact replays from this directory.

```sh
cc -O2 -std=c11 -Wall -Wextra -Werror interval_envelope.c -o /tmp/a093811-envelope
/tmp/a093811-envelope 18 4 20000 5
/tmp/a093811-envelope 19 4 20000 5
python replay_leaders.py k18-digit-leaders.json k19-digit-leaders.json
```
