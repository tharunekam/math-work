# Fixed points with largest prime factor 61

Every nontrivial A067599 fixed point has a prime factor at least 67. The prior smooth-number checks cover largest prime factors through 59. The adjacent integer certificate excludes 61 for all possible exponents from 1 through 16, including the product/concatenation equality itself.

Both replays use the original prime-power bounds and meet-in-the-middle search in `largest_prime.mjs`. They use different congruence bucket widths and modular inverse computations. Across the 16 terminal exponents the readers agree on 3,061,479 prefixes, 170,223,353 suffixes and 2,723 candidates after the full modular test. None of those candidates equals its decimal code. For exponent 2 the search includes 90,239,224 suffixes and 659 full modular candidates. The check uses arbitrary-precision integer arithmetic.

Run `node replay_largest61.mjs` to repeat both searches and compare every field with the stored results. No Lean kernel receipt is asserted for this enumeration.
