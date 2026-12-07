# Trailing decimal zeroes force large support and decimal length

Let a nontrivial fixed point N have r distinct prime divisors, s of them of exponent one, and largest prime q with exponent b. Suppose 10^t divides N, where t≥1. Write N=A·10^d+b, where d is the number of decimal digits of b. Since 0<b<10^d, t<d, and 10^t divides b. Thus b≥B=10^t. The terminal-exponent rank bound and the low-arity exclusions imply r≥b+2. In particular q exceeds 5. If t≥2 then 2, 5 and q are three distinct repeated prime factors and r≥s+3.

The gain bound from `singleton-count-gain.md`, retaining the exponent at q, is

    q^(b−2) < 100^s G b,        G = 10^27/402245102011858274169 < 10^7.

The sequence q^(j−2)/j increases for j≥2. Hence q^(B−2)<100^s G B. As q≥r≥B we have t(B−2)<2s+t+7, giving the unconditional ordinary inequalities

    2s ≥ t(B−3)−6,               2r ≥ t(B−3) for t≥2.

They can be strengthened by iteration. Starting with a proved r≥R, q is at least the Rth prime P. Let d₆₄=floor(log10(P^64)), computed exactly as decimal length minus one, and E=floor(d₆₄(B−2)/64). Since P^(B−2)≥10^E, the strict gain inequality forces 2s≥E−t−6. Raise R to the maximum of its current value and ceil((E−t−6)/2)+3 if t≥2 (use +1 for t=1), repeating to stability. There is no floating-point logarithm in the attached computation. Its integer loop arithmetic has absolute values below 2^53 for the six tabulated cases.

For any retained R, the prime digit count is at least R + sum_{10^k≤P} (R−π(10^k−1)). The total exponent digit count is at least R+t, because the terminal exponent uses at least t+1 places.

| final zeroes at least | distinct primes at least | largest prime at least | decimal digits of N at least |
| ---: | ---: | ---: | ---: |
| 1 | 12 | 37 | 33 |
| 2 | 141 | 811 | 537 |
| 3 | 2127 | 18587 | 11339 |
| 4 | 27493 | 318653 | 181437 |
| 5 | 333585 | 4771069 | 2579169 |
| 6 | 3906239 | 66181457 | 34402062 |

Run `node terminal_zero_support.mjs` to regenerate the complete intermediate inequalities and prime counts in `terminal-zero-support.json`. These are conditional restrictions on any hypothetical fixed point and do not decide the registered existential statement.
