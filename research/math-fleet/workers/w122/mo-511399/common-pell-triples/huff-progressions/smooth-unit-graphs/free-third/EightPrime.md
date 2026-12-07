# Eight-prime destination obstruction

The theorem with an arbitrary third coefficient holds with all primes through 19. Fix ANY two coefficients a<b of a hypothetical six-input triple. At least one marked x then has a prime factor greater than 19 in the numerator or denominator of a(1+bx)/(b−a) or b(1+ax)/(b−a). The third coefficient remains completely unrestricted and can lie on either side of the chosen two.

The complete 3,649 S-unit ABC triples yield the finite normalized first-pair input sets in the earlier reduction. The exact modular-mask search has 711 scale/pair blocks, visits 518,668 partial choices, excludes 473,685 empty-residue branches, and returns 7,397 six-sets. They are covered by 323 explicitly stored three-equation systems with distinct quadratic fields. The unchanged norm-orbit verifier closed every one, in a total 7,522,760 modular tests.

At the final six-equation check, 5,021 cases permit only the lower of the chosen coefficients, 2,350 permit only the upper one, and 26 have no positive remaining coefficient. Each possibility therefore fails distinctness. A separate Python implementation loaded all exact field outputs and checked every covering index and all six original integer square conditions. It reproduced these counts exactly.

The included replay regenerates the ABCs, divisor-origin pairs, modular six-sets and deterministic triple covering. It verifies each field separately with bounded process memory. The source `cover.py` creates the covering, and `large-prime-certificate.json` pins every input triple and every complete Pell exponent result. Its three-equation programs continue to use the original Matveev bound.

The independent native replay of all 64 earlier five-prime cases also passed after isolating the norm cache by process. The canonical JSON of all 64 results has SHA-256 8e32817c85fa62b425699e9cdf000f5a20cd154a4b03b36406cef37e3877220e.