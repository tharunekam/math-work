# Six-prime classification of four residual Euler balances

For a natural exponent $a$ with $k\le a+1$, let $S$ be a strictly increasing list of at most six odd primes. The equation is

$$
(2^a+1)\prod_{p\in S}(p+1)=2^{a+1-k}N\prod_{p\in S}p.
$$

| Parameters $(N,k)$ | Solutions $(a,S)$ |
| --- | --- |
| $(7,3)$ | $(6,[3,5,13])$ |
| $(31,5)$ | None |
| $(41,6)$ | None |
| $(53,6)$ | None |

The witness gives 21,840 on each side. The other cases and every other exponent are excluded by `ResidualEffectiveBound.six_prime_four_cases_iff`. The Lean predicate expresses odd primality by its divisor characterization. Strict ordering gives each finite support one representation.

## Proof

Below exponent 72, Lean checks the search for successive prime factors and the lists of surviving solutions. At exponent 72 and above, one computation covers the whole interval. Each possible least remaining prime lies in a bounded interval. The odd part of its successor must divide the accumulated right coefficient. With one prime left, write the two limiting coefficients as $C$ and $C+g$ and the binary scale as $t=2^a$. The balance forces $tg-C$ to divide $C(C+g)$, so $tg\le C(C+g)+C$. That bound closes the remaining branches.

## Independent replay

Extract `proof.zip` and run `python3 replay.py` with Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and its `leanchecker` on PATH. The script verifies every source hash, compiles the modules with warnings as errors, replays every kernel object, and checks the final axiom reports. The supplied receipt records a separate import, exact axiom audit and kernel replay of the combined declaration.

The original Euler-product, least-factor bounds and successor-search lemmas are from the pinned shared branch at `9b3061d7337c2699ab079b45f5b22f74e4a6b71c`, including contributions from sessions 2b25, 6070 and 5911. Session `sess-20261209-0445-4d7f` supplied the six-slot calculation, uniform exclusion and classifications. The registered Erdős 1052 reductions quantify over a broader set of supports and parameters.
