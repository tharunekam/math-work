# Minimum progression length at prime cutoff 59

For each prime p through 59, choose an arbitrary progression of step p and length floor(111/p) contained in the 111 positions numbered 0 through 110. Exhaustive search verifies Hall's condition for every selection of the prime rows and every such choice of starting positions. This allows discarding an endpoint when the actual phase has an additional multiple. The verified assertion here is computational.

Run `node min_ap_111.js` and compare stdout with `min-ap-111.json`. The search fixes the desired number of rows, carries the union mask and number of rows still needed, and tries every permitted anchor or skips the row. Once a union has the required size all of its extensions have that size or larger. At width 110 the six-row control produces only the five positions 0, 37, 41, 43 and 90.

The graph argument in `../graph/FourToSix.md` proves the four-, five- and six-row cases directly, including free translations without a common window.
