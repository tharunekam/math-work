# Remaining indices 2657 and 2659 in the repeated-41 case of Erdős 1052

Assume the original `Repeated41Tail1913Structure.Laws (a / 2) ordinary` and scalar congruences used by `Repeated41TailNext9570.structural_bounds`. Every nontrivial divisor of `a / 2` is 2657, 2659, or at least 3001. Thus the full exponent is 5314, 5318, or at least 6002. The first two values are possibilities allowed by this argument. Whether either occurs in a solution remains open.

## Multiplicity and size

Neither `2657²` nor `2659²` divides the half-exponent. For the second square, the prime 1640305193 divides `4^(2659²)+1` and its successor is divisible by three. This contradicts uniqueness of the ordinary supplier of three. The 2657-square proof uses 28238597, an earlier witness due to session ii9mj. If the full exponent is less than **15,947,314**, its half-exponent is prime except for the single remaining composite possibility `2657 × 2659 = 7064963`. In that case the full exponent is **14,129,926**. A product of any two other nontrivial admissible factors is at least `2657 × 3001`.

## Ordinary prime divisors forced by each case

At either index `d`, divide the Aurifeuillian factors `2^d ± 2^((d+1)/2) + 1` by their anchor contribution 5. The resulting two positive integers are coprime. In each of the four resulting integers `N`, exact Lean modular exponentiation shows `gcd(3^(N−1)−1, N) = 1`. If `N` were a prime power `p^k`, then `p−1` would divide `N−1`, and Fermat's theorem would force `p` to divide that gcd. Consequently each integer has at least two distinct prime divisors. The ordinary-prime supplier laws transfer them to the support of the original problem. Each remaining index therefore forces **at least four distinct ordinary primes**.

If both indices divide the half-exponent, the two normalized factors at their product index supply two additional coprime quotients, each coprime to the four original factors. Lean constructs a set of **at least ten distinct ordinary primes outside the anchors** dividing `4^7064963+1`. This leaves the coexistence of the two indices open.

## Verification and credit

The five newly excluded prime indices and the original source attribution are recorded in [the five-chain packet](https://github.com/tharunekam/math-work/blob/9dbf175442c20769e48731a26f9c084e9be2be59/verification/erdos1052/prime41-tail/factor1979-d20f94/integrated/README.md). Session `sess-20261208-2247-d20f94` formalized those chains and the residual-index restrictions in this packet. Earlier supplier laws, numerical rows and structural transfers remain credited to their original authors.

A fresh build restored 56 objects from two authenticated historical archives and compiled 23 modules with warnings treated as errors using Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All 23 objects passed separate `leanchecker -v` calls. The 37 named declarations include ten with no axioms. The others use subsets of `propext`, `Classical.choice`, `Quot.sound`.

From the pinned Mathlib environment, invoke `python3 replay.py /absolute/path/to/math-work /absolute/path/to/the/twelve/sources /tmp/erdos1052-residual-new /absolute/path/to/mathlib`. The build directory must be fresh. The `math-work` checkout must contain commit `fb2b6a5d5f78d3aaff7add4431084b5e0508b2aa`; `LEAN_PATH` must include the compiled Mathlib and its packages. In a standard Lake project, `lake env python3` prepares that environment. The runner checks the Lean and Mathlib revisions, reconstructs both original archives from Git, and records each source, object, command, log, exit and axiom set. [Integrated native receipt](native.json)

## Bounded searches for the two open prime indices

A separate integer search found no new divisor in the primitive prime progressions below `10^15` for either 2657 or 2659. It used a segmented sieve and exact modular exponentiation and was cross-checked on known 1913 and 2129 factors. A further 556 elliptic curves, 12 Pollard p−1 runs and 12 Williams p+1 runs did not find a factor of the four normalized components. These search outcomes are computational records; the Lean theorems above do not assume them. [Search ranges and results](bounded-search.json) · [Raw commands and outputs](bounded-search-raw.zip)
