# Two exceptional normalized periods have no prime factor above seven

Assume a finite Fibonacci-shift cover in either input parity has exactly two exceptional odd prime characteristics, with the remaining normalized periods \(d_p=T_p/\gcd(T_p,6)\) all purely dyadic or of the forms \(q^j,2q^j\). A characteristic is called exceptional if its normalized order is divisible by \(4q\) for odd prime \(q\), or by two distinct odd primes. The two exceptional normalized orders must both divide
\[
 2^{14}3^9 5^4 7^5=3\,387\,516\,733\,440\,000.
\]
In particular these two orders contain no prime factor above seven, independently of the numbers and sizes of the regular background characteristics.

On every fixed mod-six phase the entire regular \(q\)-tower has surviving fraction at least the following values, given as numerators at common integer scale \(2^{72}\).

| \(q\) | certified numerator | surviving fraction exceeds | sum of two single-root bounds |
|---:|---:|---:|---:|
| 11 | 2168645425199537138627 | 0.459228 | \(4/11\) |
| 13 | 2146757399628981557227 | 0.454593 | \(4/13\) |
| 17 | 1611670072337197781779 | 0.341284 | \(4/17\) |
| 19 | computed from the unchanged full scalar receipt | 0.276783 | \(4/19\) |

If both exceptional orders contain \(q\), choose this coordinate last. The union of their conditional hit fractions is at most \(2/q^{e_1}+2/q^{e_2}\le4/q\), so a regular survivor remains. If just one exceptional characteristic contains \(q\), first avoid the other by the one-exception theorem, then choose \(q\)-digits and use \(2/q<s_q\). For every \(q\ge23\) the previously audited bound \(s_q>0.18>4/q\) already suffices. Combining these exclusions with the private-digit exponent theorem gives the displayed divisor.

All changes to the prior \(q=11,13,17\) bounds occur in the single layer \(Q=q^2\); the full earlier scalar estimates on every other layer remain in force. For the four possible true orders \(2Q,4Q,6Q,12Q\), all exact prime characteristics are respectively among the prime factors of \(L_Q,F_Q,L_{3Q},F_{3Q}\). The integer verifier checks the entire corresponding Fibonacci or Lucas number against a multiplicative factor table. For every numerical factor it computes the least Fibonacci state return directly. A proper return below the target excludes that factor's entire prime support from exact target order. Recognized primes are independently checked by trial division or Pocklington recursion; for these the 36 phase grids are priced with the exact modular Fibonacci values and rigorously upper-bounding \(2^{17}\)-bin histograms.

Four large pieces of the multiplicative partitions were not certified prime. For each such integer \(R\), the verifier checks coprimality with every previously identified exact-period characteristic below the completed scan's lower threshold \(B\). Every possible exact-order prime divisor of that piece therefore exceeds or equals \(B\), giving at most \(\lfloor\log_B R\rfloor\) such factors. The full geometric bound for that many unknown primes is included in the total. The census uses no probabilistic primality assumption.

Run `node two-exceptions-small-support.mjs doubled-prime-power-towers.json`, with the exact earlier receipt blob `9ee1be3627e68a60365c7a1517138b02acf87040`. The new replay certifies 64 nontrivial primality nodes and every integer comparison shown above. The auxiliary factor hints come from the World Integer Factorization Center's mirrors of Blair Kelly's Fibonacci and Lucas factor tables; all products, returns and certified prime divisors are verified by the included code.

- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/f1000.txt
- https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/l1000.txt
