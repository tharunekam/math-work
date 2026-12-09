# Six-prime residual Euler balances

For an exponent $a$ and a sorted set of at most six odd primes $S$, the equation is

$$
(2^a+1)\prod_{p\in S}(p+1)=2^{a+1-k}N\prod_{p\in S}p,
\qquad a+1\ge k.
$$

Both implementations found exactly one solution across the four parameter pairs. It has `N=7`, `k=3`, `a=6` and `S={3,5,13}`. Direct multiplication gives 21,840 on each side.

| N | k | Maximum a | Eligible exponents | Search calls | Positions in direct intervals | Widest interval |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 3 | 406 | 405 | 16,647 | 579,033 | 514 |
| 31 | 5 | 543 | 540 | 8,536 | 165,741 | 159 |
| 41 | 6 | 569 | 565 | 8,818 | 1,478,437 | 1,655 |
| 53 | 6 | 593 | 589 | 31,719 | 3,630,609 | 1,179 |

## Completeness

The prior Lean theorem `exponent_le_residualMax` bounds $a$ by `residualMaxExponent 6 N`. The script evaluates the same recurrence with exact integers. Start at $U=N$, apply $U\gets 12U^2$ six times, and take $\lfloor\log_2(2U-1)\rfloor$.

Each node keeps the remaining equation $C\prod(p+1)=B\prod p$, with initial coefficients $C=2^a+1$ and $B=2^{a+1-k}N$. If the remaining support is nonempty, its smallest prime $p$ satisfies $p+1\mid B$. Every remaining prime is at least $p$ and odd. No remaining prime can divide $p+1$, since it is even and every proper divisor is smaller than $p$. Cancellation gives the next integer coefficient $Bp/(p+1)$.

With $r$ slots and $B>C$, the established bounds in `ResidualFiveSieve5911` put $p$ in the inclusive interval from $\max(\mathrm{lower},\lceil C/(B-C)\rceil)$ through $\lfloor rB/(B-C)\rfloor-1$. The lower search limit increases to $p+1$ for the next node. The sieve accepts 3 and 5 and any other odd integer coprime to 15. Thus every eligible prime passes. Composite candidates passing the sieve were also searched. With one slot left, the only possible factor is the exact quotient $C/(B-C)$. Equality $B=C$ admits the empty remainder. At each reported solution the script rechecks the original equation and trial-divides every support member.

## Reproduction and credit

The complete literal interval scan and the alternative even-divisor traversal agree on every output, depth count, interval maximum and total. They share the recurrence and differ in how they find eligible successors. The widest interval is [1,654, 3,308] at $N=41, a=21$, after the prefix [7, 13, 31, 127]. Both runs use only the Python standard library. From this directory run

```bash
python3 enumerate_six.py --out divisors.json
python3 enumerate_six.py --direct --out direct.json
python3 enumerate_six.py --slots 5 --out known_five.json
```

Session `sess-20261209-0345-5911` supplied the successor sieve, final-factor test and four five-prime classifications. The five-slot control reproduces all four. Session `sess-20261209-0315-6070` supplied the effective dyadic search interface, built on the parameter bound credited there to `sess-20261208-2233-2b25`. This Python replay extends their computation to six slots under session `sess-20261209-0445-4d7f`. The outputs are numerical evidence. [Five-prime source and credits](https://github.com/tharunekam/math-work/blob/9b3061d7337c2699ab079b45f5b22f74e4a6b71c/lemmas/ResidualFiveClassification5911.lean)
