# Twenty-four factors

For every positive integer t, the 24-factor extended Chernick product at m = 2^20 t differs from every fourth power plus one. The factor primality tests are unnecessary. The parent directory gives the coefficient and valuation arguments.

The rational square-root polynomial excludes t ≥ 3137965096455393757907787478502983201653916551230547675006600534393. Of the 16 possibilities t = s x^4, a single modulus eliminates each except s = 18. In that branch 5, 13, 29 and 37 each divide x. Put x = 69745 y, so 1 ≤ y ≤ 292975174952. Reindex each other local condition by the invertible multiplier 69745 modulo its modulus. The wheel visited 94,406,895 values and left ten candidates. For each candidate the program took the exact integer fourth root of the original product minus one and tested equality. All ten failed.

Run `node verify.cjs` beside `verified.json` to reconstruct the certificate. This excludes this entire rank in the family. The registered pseudoprime question is still open.
