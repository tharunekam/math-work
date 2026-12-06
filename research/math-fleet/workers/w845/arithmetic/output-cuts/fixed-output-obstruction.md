# Fixed output obstructions for the nine-factor Newman problem

Let C be the complete product of the nine signed series in the main question and let J be the degree-135 signing in ../seed135-signs.json. In this calculation all nine input sign words can vary, including their very first signs.

* If C agrees with J's product through degree 133, it cannot be flat through degree 139.
* If C agrees with J's product through degree 131, it cannot be flat through degree 143.

Thus any infinite construction must change at least one output coefficient by degree 131. The known degree-135 example still proves existence through that degree. These assertions concern the unshifted series.

Write H(A)=x A'/A. Because all constants are one and H is additive on products, H(C)_n=H(F_1)_n whenever gcd(n,210)=1. The unsigned nine-part parity independently fixes which coefficients must vanish; every remaining coefficient has exactly two choices under flatness. The BigInt enumeration from the empty first word through degree 131 visits 3,023,653 nodes and leaves precisely 576 words. The independent modular search reproduces the full list. The second BigInt verifier extends every one of them, comparing the necessary identity at each coprime index against every parity-compatible output. Holding the output through degree 133 gives 16 continuations to 139 and zero compatible pairs. Holding only through degree 131 gives 64 continuations to 143 and zero compatible pairs. With the latter cut a total of 12,800 compatible pairs do survive through 142; they comprise 22 distinct output words and 3,840 distinct raw first words, indexed in candidates142.json. The eight remaining factors must still be recovered. No budget cutoff was used in the BigInt verifications.

Reproduce from this directory using Node. Read the nine .rows from ../seed135-signs.json. Call allFirstRows(rows,131) from first-rows-bigint.js (frozen-raw-search.js is provided here) to obtain .words, and use product(signRows(rows,135),135) from frozen-raw-search.js for J. For each (B,N) in exact-counts.json run verify(productCoeffs.slice(0,B+1),words,N) from exact-output-cut.js. The quotient and remainder convention in candidates142.json references the identical ordered inventory in first131.json.

The completely free later output signs encompass periodic and nonperiodic targets alike. No bound for outputs differing earlier, or verdict for the original infinite theorem, follows from this enumeration.
