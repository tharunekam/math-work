# Signed-factor expansion modulo powers of two

Write each signed row as its all-positive row minus twice the series of negative-sign indicators. On multiplying nine rows modulo (2^w), a subset of at least (w) indicator rows contributes zero. The coefficient circuit therefore includes exactly the smaller subsets and multiplies their Boolean indicators with AND gates. Its integer multipliers come from the unrestricted partition coefficients of the complementary row weights.

Each coefficient is accumulated in binary places modulo the requested power. The standalone reader reconstructs every sign, multiplies all nine factors with BigInt, checks the circuit residue at every degree, and reports whether the exact integer product is flat.

At unshifted degree 6 there are 634 normalized exactly flat signings. The complete modular model counts at widths 2, 3, 4 and 5 are 4,096, 680, 634 and 634. The degree-131 signing and an independently chosen extension of its degree-117 prefix both reproduce through the modular and direct integer routes.

```sh
node modular-subset-run.js 131 4 117 seed131-signs.json
node modular-subset-run.js 137 3
```

The second command leaves all sign rows free, subject to the normalization of the first sign. A modular witness must pass the exact convolution test before it can count as a new finite signing. The infinite theorem remains open.
