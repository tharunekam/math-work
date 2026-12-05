# A necessary number of distinct odd primes for a finite Fibonacci–Catalan progression wheel

Let \(N\equiv R\pmod M\) be a fixed positive-integer progression. Fix its target parity, adjoining the prime 2 to \(M\) when necessary. Representations in question use an odd prime, \(F_s\) with \(s\ge2\), and \(C_t\) with \(t\ge1\). A progression containing no such representations must have at least 14 distinct odd primes dividing its modulus for odd targets, and at least 18 for even targets. These are lower bounds; no wheel attaining either number is claimed. An odd original modulus has a refinement of either parity with the same odd prime support.

## Why three odd hits per index are necessary

Consider Fibonacci indices of parity opposite to the target *value*: \(F_s\) even if \(R\) is odd, \(F_s\) odd if \(R\) is even. Thus \(R-F_s\) is odd, and the eligible Catalan rows have even \(C_t\). Call an odd prime \(p\mid M\) a hit when \(p\mid R-F_s\).

If there are zero hits, take an even Catalan divisible by all odd primes in the modulus. One hit can be escaped with an even Catalan supported exactly on that odd prime. If there are two hits, use the two-odd-support theorem to obtain an even Catalan coprime to those two primes and divisible by all the other odd primes of the modulus. These statements are proved in blobs a009469fb31ec5511eb141dffbdb15a3ed9fb9a3 and 69d5ee2c7d05805db8b6718f6e5a4afa6058bf4e, respectively. In each case \(R-F_s-C_t\) is coprime to the modulus containing 2. Dirichlet's theorem supplies infinitely many represented targets, contradicting exclusion. Finite shifts of the index origin do not change periodic densities. Each opposite-parity Fibonacci index in an excluding wheel must therefore have at least three distinct odd hits.

## Frequency of one prime

For an odd prime \(p\), let \(\pi(p)\) be the period of the Fibonacci pair \((F_s,F_{s+1})\bmod p\). Define \(\kappa_p\) for the chosen branch as the maximum, over the assigned residue \(a\bmod p\), of the conditional frequency of \(F_s\equiv a\bmod p\) on that branch. The required three hits at every index imply \(\sum_{p\mid M,\ p\text{ odd}}\kappa_p\ge3\), by averaging over a common full period. This argument permits each prime to attain its own optimal residue and so gives a phase-independent upper bound on available coverage.

For odd \(p\ne5\), take roots \(\alpha,\beta\in\mathbb F_{p^2}\) of \(X^2-X-1\), so \(\alpha\ne\beta\) and \(\beta=-\alpha^{-1}\). If \(F_s=a\), then for \(\epsilon=(-1)^s\), \(x=\alpha^s\) solves
\[
 x^2-a(\alpha-\beta)x-\epsilon=0.
\]
For each of two signs there are at most two possible \(x\). Each pair \((x,\epsilon)\) determines \(F_s,F_{s+1}\) by Binet's formula, and the Fibonacci pair cannot repeat within its period. Thus no residue occurs at more than four indices per period. The exceptional prime 5 is handled by direct enumeration.

A third of all indices have \(F_s\) even because this is equivalent to \(3\mid s\), and two thirds have \(F_s\) odd. Intersecting with a branch can only decrease unconditional frequency, so \(\kappa_p\le12/\pi(p)\) on the even-\(F_s\) branch, and \(\kappa_p\le6/\pi(p)\) on the odd-\(F_s\) branch.

## Exhaustive short-period computation

For every \(1\le d\le120\), factor the positive integer \(\gcd(F_d,F_{d+1}-1)\) by trial division. A prime with \(\pi(p)\le120\) occurs because it divides this gcd when \(d=\pi(p)\); conversely every factor has \(\pi(p)\mid d\). The union has exactly 70 odd primes. For each, enumerate its full Fibonacci period and form the histograms on both parity branches over \(\operatorname{lcm}(3,\pi(p))\). These histograms give exact rational \(\kappa_p\). Any odd prime not in the list has \(\pi(p)\ge121\) and is covered by the preceding tail inequalities. The complete list of 70, both conditional fractions, the top lists and rational sums are in the receipt.

| Target parity | Fibonacci branch | Number of largest possible \(\kappa_p\) summed | Sum | Smallest frequency used | Upper bound for each unlisted prime |
|---|---|---:|---:|---:|---:|
| Odd | \(F_s\) even | 13 | \(27451/9240<3\) | \(3/22\) | \(12/121\) |
| Even | \(F_s\) odd | 17 | \(354187/120120<3\) | \(8/88\) | \(6/121\) |

Each cutoff exceeds the respective tail upper bound, so the sums are valid over **all** odd primes. Fewer than 14 or 18 odd prime divisors respectively cannot supply the required third hit at every branch index.

## Replay

Download Git blob b1b7599825ff2863f9025ec48db508bb9ffbfdb8 from tharunekam/math-work as count-wheel-primes.mjs and run it with Node. Its stdout is byte-identical to Git blob 6355c8924cf164cff98e9e61c09b4c7c6e90a8c8. The script uses integer histogram comparisons, an integer cutoff comparison and exact rational accumulation.
