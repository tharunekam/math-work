# A nine-factor signing through unshifted degree 136

For each weight w from 1 through 9, the supplied row records the signs of positive indices. The constant sign is +1. The product of the nine signed series, with the w-th evaluated at X^w, has all 137 coefficients in {−1,0,1} through degree 136. The original product has the leading shift X^9, so the verified endpoint is 145 in that indexing.

The final coefficient is -1. Counts for −1, 0, and 1 are 30, 70, 37. The signed words have lengths 136, 68, 45, 34, 27, 22, 19, 17, 15. The checker rebuilds the entire product in BigInt and compares its coefficients with the data. Run `node check.js witness136.json`.

The search started from the independent 135 witness in Git blob 13e860e884a48a88fe88cc35354fb7d0f325e62a, truncated at 68. It refactored the weight-4 and weight-6 pair modulo X^69, beginning at weighted degree 24. The two new lower rows preserve the earlier full product. All nine rows and all product coefficients beyond 68 were free. A deterministic beam of width 1200 retained partial words with flat coefficients and ranked their unconstrained future coefficient vectors using the covariance of the remaining sign columns. The two programs use independently ordered integer convolutions for positive verification.

For this particular complete raw word the unfinished next coefficient is -10. The only new sign at prime degree 137 comes from weight one. Its two choices yield -11 and -9. Other signings through 136 may extend. This is finite evidence for the signed partition problem.
