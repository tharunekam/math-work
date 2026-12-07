# Independent decimal-period replay

The available JavaScript runtime executed the same decimal carry recurrence as inverse_period_digits.py with a faster ordered-factor parser.

The parser accepts additional ordered factorizations with composite bases. A zero result therefore excludes actual prime-factor encodings. The square-root cutoff is sound because any remaining factorization with at least two factors has its smallest factor at most the square root of the represented integer. The single-factor exponent-one case is checked separately.

Every denominator is generated from a fully factored repunit. Exact multiplicative order is checked by excluding divisors of the repunits at each maximal proper divisor of the period. Complete divisor coverage is claimed only after all input factors pass recursive full Lucas certificates.

## Completed scopes

Periods 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 98, 99 and 100 are complete with certified factorizations. Their 483834 exact-order denominators produced 2193594 valid-width candidates and zero relaxed encodings.

Periods 84, 90 and 96 have reproducible partial cursors. Their input factors are certified. Period 97 has a complete negative divisor enumeration conditional on the remaining factor certificate for 109399846855370537540339266842070119107662296580348039.

All 866 primes in the saved certificate pool were independently reverified from serialized JSON using exact BigInt arithmetic. The proof checks the complete factorization of p-1, all recursive prime predecessors, the Fermat power, and every required coprimality condition. Primality screens are used during certificate construction. Every reported certified prime passes the full recursive proof.

Seventeen completed earlier periods reproduce their original denominator and width counts exactly. The known 7^4 and 3^7 prefix families are positive controls with exact periods 199 and 930.

## Reproduction

Run a single period with Node.js from the research directory.

```sh
node inverse_period_relaxed_runner.mjs 85 period85.json
```

The runner verifies the relevant Lucas certificates before enumeration. It checkpoints the actual source and input SHA-256 digests and refuses a mismatched continuation. The larger pending periods can be resumed through this same entry point. The registered root remains open.
