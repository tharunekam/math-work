# A shorter finite test after six shifts

Let W=360360, let n be a positive multiple of W with n≤X, and let τ be the positive divisor count. Write the budget at shift k as τ(n−k)≤k+2, for 1≤k<n. The term m=0 in the original supremum has σ₀(0)=0. Test the six budgets at D={1,2,3,4,6,12} first. If they pass, each q=n/d−1 for d∈D is prime. Indeed n/d is divisible by every prime divisor of d and by 3, as one checks from the factorization of W. Thus gcd(q,d)=1 and q is 2 modulo 3, so q is nonsquare. Also q≥30029. A composite nonsquare q has at least four divisors, hence τ(n−d)=τ(d)τ(q)≥4τ(d)>d+2 for every d in this list.

For a tested prime p between 17 and 97, if k≡d modulo p for some d∈D, then p does not divide n−k. Otherwise it divides n−d=dq, impossible because d<p<q and q is prime. The exclusions are taken together with gcd(n−k,W)=gcd(k,W). For each k the program computes the exact maximum divisor count in the larger set of 1≤m≤X meeting just these restrictions. Whenever this maximum is at most k+2, this budget holds automatically. The remaining offsets, restricted to k<n, suffice to check n.

The reference splits m into its part supported on the primes through 13 and a coprime remaining part. At fixed gcd with W, a smooth part dominated in both size and divisor count can be discarded. For the remaining part, moving exponents to the first admissible primes and sorting exponents in decreasing order preserves τ and can only decrease the product. The listed admissible primes have product exceeding X, so the list covers every exponent pattern needed. Combining the two nondominated lists by binary search computes the maximum. The calculation starts with the independently reproduced wheel-only lookup in exact_window.json.

| Endpoint bound X | Offsets before the six tests | Further offsets if all six pass | Total sufficient |
| --- | ---: | ---: | ---: |
| 10²⁴ | 83,000 | 61,297 | 61,303 |
| 2·10²⁴ | 93,764 | 68,423 | 68,429 |

The largest remaining offset is 1,081,080 for both bounds. Attainment under the six simultaneous budgets is open. These are sufficient verification sets, and this calculation does not search endpoint candidates.

From this directory run `python3 conditioned_window.py exact_window.json` and compare the output with `conditioned-window-output.json`. The SHA-256 values cover the increasing list of further offsets, each encoded as a decimal integer followed by a newline.
