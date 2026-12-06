# Square classes on the 44,397 projected large coefficients

On every source row from TwoSmallCoefficients.md, the additional scan covers all positive inputs x≤10^150 with d=sf((1+ax)(1+bx))≤10000 supported on primes at most 97. It also checks the full square classes at the smaller known seed heights within the factoring limits of the earlier bounded-kernel routine. The projectors and their finite completeness arguments are in the adjacent Pell secant packet and ArbitraryInputIntervals.md.

The 3,999,956 square classes left 1,943,532 after necessary modular filters. The resulting 23,566,016 candidate positive heights were checked by exact integer square roots. The original distribution of 18,874 two-mark and 25,523 three-mark curves persisted in this scan. The coefficient range is 10^12<c≤10^150.

Run `node large-coefficient-kernel.mjs 1 2 96 150 1000000000000 97 10000 150` for the first pair and repeat with the remaining first pairs from the receipt.
