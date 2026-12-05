# The first 81,936,666,713 triangular inputs in the 24-digit layer

No A087597 member occurs at any input index from **447,213,595,500 through 529,150,262,212**, inclusive. These are exactly the 81,936,666,713 triangular inputs $x=T(n)$ satisfying $10^{23}\le x<14\cdot 10^{22}$. The smallest remaining triangular input is
$$T(529150262213)=140000000000307902959791.$$
Combined with the [complete 23-digit census](../layer23/README.md) and its earlier prefix, the uninterrupted sequence has exactly 147 members through index 529,150,262,212 when zero counts first.

| Decimal prefix of $T(n)$ | New index intervals | Newly tested indices |
|---|---:|---:|
| 10 | 87 | 21,577,980,482 |
| 114 through 119 | 50 | 12,404,493,104 |
| 12 | 81 | 20,004,002,802 |
| 13 | 77 | 19,248,310,854 |
| **Total** | **295** | **73,234,787,242** |

The earlier repdigit archive had covered the first 250,000,000 indices whose triangular input begins with 10. The transform-band and repdigit archives together had covered the four decimal prefixes 110, 111, 112 and 113. The table consists only of additional, disjoint intervals. The last tranche covers all indices 509,901,951,359 through 529,150,262,212.

The verifier checks the source digest, decimal prefix of both endpoints, disjointness against the earlier archives, and the exact union of consecutive index intervals from the lower decimal-length boundary. It recomputes all witnesses and their ranks within this prefix.

~~~sh
python3 verify.py
~~~

Passing `--replay` repeats every new interval scan with the archived C++ enumerator. Its arithmetic, independent control comparisons, and the separate output-band proof are recorded in [the scanner archive](../../growth/neighborhoods24/README.md).
