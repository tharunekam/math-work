# The conductor bound for six positive square-producing inputs

Let \(0<a<b<c\) be integers. If six distinct positive integers \(x\) make \((1+ax)(1+bx)(1+cx)\) a square, the conductor of its elliptic curve is at least **500,000**. Among all curves of smaller conductor the unique coefficient triple with at least five positive inputs is \((1,5,26)\). Its complete positive input and ordinate pairs are

| Input | Positive square root |
| ---: | ---: |
| 1 | 18 |
| 4 | 105 |
| 24 | 1,375 |
| 97 | 10,962 |
| 17,480,760 | 833,320,674,911 |

The conductor is the conductor of the rational elliptic curve, which is invariant under rational isomorphism and rational isogeny. Arbitrary positive coefficients are permitted. On dividing the coefficients by their greatest common divisor \(g\), multiply each input by \(g\). This leaves each product unchanged and gives a rationally isomorphic curve. The unique primitive five-input chart contains input 1, so no \(g>1\) yields a further triple with five.

## Input curves and complete groups

The three distinct rational roots give full rational two-torsion. Cremona's 50 pinned `allgens` files contain 3,064,705 rational isomorphism classes of conductor below 500,000. Reading torsion structures in every row gives 45,027 split rank-zero classes, 50,628 split rank-one, 6,097 split rank-two and 20 split rank-three. These are all 101,772 possible classes. Each group is given with its full free basis and torsion generators. The conductor census and Table Two are described in [Cremona's database documentation](https://johncremona.github.io/ecdata/). The immutable dataset is [JohnCremona/ecdata at 6fedd3ab](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allgens).

The independent [torsion classification](../../torsion-classification/RESULTS.md) gives at most one positive input on every rank-zero curve. The [rank-three proof](../AllOriginsRankThree.md) covers all twenty rank-three records, checks every rational origin and leaves at most three inputs on any chart. The verifier compares its twenty source headers to the direct rank census.

For ranks one and two, [the height and lattice argument](RankTwoRichCurves.md) applies the two necessary coordinate inequalities on the coprime-root chart, bounds the canonical height in terms of the raw abscissa, and uses explicit elliptic-logarithm bounds, outward intervals and exact lattice reduction to bound every possible Mordell–Weil word. Work in the resulting box includes each torsion coset. Necessary rational gcd inequalities for common origins lead to a finite denominator enumeration, followed by integral-coefficient, integral-input and original-square checks. These conditions include arbitrary rational origins. The selection by number of tabulated integral points in the previous 51-curve calculation was dropped for this run. The computation takes its points and groups from the complete generator tables.

All 56,725 required records returned successfully. The finite boxes supply 5,002,583 word representatives, and 819,972 remain after the proved real-logarithm and height filter. There are 46,141 model-indexed eligible rational abscissas. Only `21840f2` gives a chart with five, independently agreeing with its [full chart classification](../AllOrigins21840f.md). The rank-one and rank-two program reports all charts with at least five positive inputs; lower multiplicities are outside this particular output.

## Replay

Run these commands from this directory with Node.

```sh
node verify-conductor.mjs
node verify-conductor.mjs sources
node catalog-host.mjs 0 50
node verify-conductor.mjs artifacts
```

The receipt records the complete original SHA-256 digest and selected-input digest of each of the 50 ranges, plus the SHA-256 of its entire newline-delimited per-curve result file before compression. It also records rank counts, word counts, eligible counts and every five-input output. `sources` rechecks the original data and rank partition. `artifacts` reopens the full 50 compressed outputs and recomputes every summary and output digest. The same 50-source replay was separately submitted as run [47691034709](https://github.com/tharunekam/math-work/actions/runs/47691034709). This receipt records the completed local computation.
