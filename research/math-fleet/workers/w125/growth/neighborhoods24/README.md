# Five complete 24-digit output bands

The exhaustive interval searches in this archive and the [input-prefix archive](../../census/layer24-prefix/README.md) cover all **71,558,512,544 triangular inputs** with 24 digits and $D(T(n))<5\cdot10^{21}$. None has a triangular transform. The two new archives together add 137,259,428,247 disjoint 24-digit inputs across their full ranges. Their input sets also include values outside the five bands.

**Any 24-digit A087597 member has output index at least 100,000,000,001 and output triangle at least 5,000,000,000,150,000,000,001.** The numerical certificate gives $j\ge10^{11}$. A separate elementary argument rules out equality by listing all nine possible digit words for $T(10^{11})$ and giving a nonsquare modulus for each. Existence of a member in this decimal length remains open. [Nine-word proof](../power-output-indices/EXPONENT_11.md)

For a 24-digit input, the padded transform has 23 digits. The first difference occupies the $10^{22}$ position and the second occupies the $10^{21}$ position. An output in band $d\cdot10^{21}\le D<(d+1)\cdot10^{21}$ for $0\le d\le4$ therefore has leading input digits $b,b,c$ with $|b-c|=d$. Conversely every such input lies in that band. Each decimal prefix $e=110b+c$ determines the interval $[e\cdot10^{21},(e+1)\cdot10^{21}-1]$. The verifier computes the exact first and last triangular indices by integer square roots and checks that the archived scan intervals cover every index, with no gaps.

| $d$ | Triangular inputs | Members |
|---:|---:|---:|
| 0 | 9,975,959,939 | 0 |
| 1 | 19,245,158,544 | 0 |
| 2 | 16,359,821,903 | 0 |
| 3 | 14,041,956,101 | 0 |
| 4 | 11,935,616,057 | 0 |
| **Total** | **71,558,512,544** | **0** |

In the fifth band 44 new intervals cover 9,854,985,236 indices. The input prefix 115, already covered in the input-prefix archive, contributes the other 2,080,630,821 indices.

The smallest transform on the complement of all archived input intervals is **5,000,000,000,012,398,305,252** at $n=948683298050$. The optimizer partitions each of the eight remaining index intervals by successive digits of $T(n)$. Each fixed prefix of the input gives a rigorous lower bound for the transform when its remaining differences are filled with zeros. Each branch intersects the index interval determined by the next input digit using exact integer square roots. Short intervals are checked directly. Once every pending bound reaches the best attained value, the minimum is proved. The final check expanded 80 prefixes and evaluated 7,843 indices directly. Rounding the complement minimum up to the next triangle independently gives the same first candidate $T(10^{11})$.

## Enumerators

The 284 new intervals are split by method. Twelve intervals, totaling 2,000,000,004 input indices, used the previous wide C++ enumerator. The other 272 intervals, totaling 62,024,641,001 indices, used the strided C++ enumerator in this directory. Reported positives, when present, are replayed by both C++ executables and a separate arbitrary-precision decimal-string calculation.

The strided enumerator first writes $n=200000q+r$. Since both $T(200000q)$ and $200000qr$ are multiples of 100000, the last five digits of $T(n)$ coincide with those of $T(r)$, including zero padding. The last four adjacent differences therefore depend only on $r$. If they are not a triangular residue modulo 625, the whole transform cannot be triangular. All triangular residues are included because $T(j+625)\equiv T(j)\pmod{625}$. Exactly 96,612 of the 200,000 index classes survive this necessary test.

For a surviving class the exact triangle is $T(200000q)+200000qr+T(r)$. The program concatenates decimal differences in four-digit groups, handling all boundaries explicitly. It next checks triangular residues modulo $7\cdot11\cdot13\cdot17$. Each prime is odd, so one complete period enumerates every triangular residue. For the final test it computes $8D+1$ in 128-bit unsigned arithmetic. A floating-point square-root estimate is adjusted using exact squared comparisons until it equals the integer square root. For the admitted domain $n\le1.5\cdot10^{12}$ the 64-bit within-block adjustment is below $3.1\cdot10^{17}$ and the full 128-bit discriminant is below $10^{25}$. The scan runs used fixed integral endpoints in this domain.

Both programs recovered four registered high positives. An instrumented version of the strided program separately evaluated a direct 128-bit digit-at-a-time transform for every surviving class in twenty disjoint intervals of 500001 indices, alongside a full run of the original scanner on each interval. The two executables gave exactly the same outputs on every interval.

## Replay

~~~sh
python3 verify.py
python3 ../../census/layer24-prefix/verify.py
python3 verify_bands.py --prefix ../../census/layer24-prefix/coverage.json
python3 minimum_outside.py --prefix ../../census/layer24-prefix/coverage.json
~~~

To repeat every original scan, pass “--replay” to the verifier. To scan every interval with the other executable, add “--cross-check”. The certificate records the exact source SHA-256 digests. The adjacent “repdigit-neighborhoods” directory contains the wide enumerator and all earlier intervals. [Earlier immutable archive](https://github.com/tharunekam/math-work/tree/246de727a1bc68fe0fe227a2f6232efbca890367/research/math-fleet/workers/w125/growth/repdigit-neighborhoods)
