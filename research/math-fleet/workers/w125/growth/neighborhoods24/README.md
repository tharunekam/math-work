# The 24-digit layer near repeated leading digits

Across **54,169,655,769 distinct new triangular input indices**, the searches in this archive found zero members of A087597. Together with the earlier neighborhood and separate input-prefix archives this determines the low-output part of the 24-digit layer completely.

**Every 24-digit A087597 member has output index at least 89,442,719,100 and output triangle at least 4,000,000,000,045,473,764,550.** This lower bound does not establish existence at this length.

The first three digits of a 24-digit input must be identical if its adjacent-digit transform is below $10^{21}$. For each $b=1,\ldots,9$ all such inputs belong to the closed integer interval from $111b\,10^{21}$ to $(111b+1)10^{21}-1$. Integer square roots give the exact first and last triangular indices. Across these nine intervals there are 9,975,959,939 triangular inputs. The previous and new scans together cover them all. The next output band, $10^{21}\le D<2\cdot10^{21}$, is characterized by three leading input digits $b,b,c$ with $|b-c|=1$. These prefixes contain 19,245,158,544 triangular inputs. After subtracting all scheduled and completed intervals, 53 new shards covering 12,206,785,226 indices completed the band. The third band, $2\cdot10^{21}\le D<3\cdot10^{21}$, has $|b-c|=2$ and 16,359,821,903 triangular inputs. A further 49 disjoint scans completed it by testing 10,723,608,194 new indices. The fourth band has $3\cdot10^{21}\le D<4\cdot10^{21}$ and $|b-c|=3$. Its 14,041,956,101 triangular inputs include 2,089,696,878 in the separately archived input prefix “114”. Fifty-one new disjoint scans, covering 11,323,302,967 indices, completed this band after the previous scans were removed. The first four bands together contain 59,622,896,487 triangular inputs. Each original interval appears separately in the certificate, and the verifier checks disjointness against every earlier interval.

For the stronger bound above, “minimum_outside.py” determines the exact smallest $D(T(n))$ over the remaining input indices after including the separate input-prefix census. This value is 4,000,000,000,023,735,071,512, attained at $n=821921867062$. The algorithm keeps the exact possible index interval for every current decimal prefix of $T(n)$. The differences supplied by the fixed prefix, followed by zero digits, give a lower bound for every completion. Each accepted child appends one possible next digit, and exact square roots intersect the corresponding number interval with the parent index interval. Short intervals are checked by direct arithmetic. Once the smallest pending lower bound reaches the best attained value, the minimum is proved. This run expanded 96 prefixes and evaluated 9855 leaf indices directly. Rounding the resulting bound up to the next triangular output gives the stated conclusion.

## Enumerators

The 240 new intervals are split by method. Twelve intervals, totaling 2,000,000,004 input indices, used the previous wide C++ enumerator. The other 228 intervals, totaling 52,169,655,765 indices, used the strided C++ enumerator in this directory. Reported positives, when present, are replayed by both C++ executables and a separate arbitrary-precision decimal-string calculation.

The strided enumerator first writes $n=200000q+r$. Since both $T(200000q)$ and $200000qr$ are multiples of 100000, the last five digits of $T(n)$ coincide with those of $T(r)$, including zero padding. The last four adjacent differences therefore depend only on $r$. If they are not a triangular residue modulo 625, the whole transform cannot be triangular. All triangular residues are included because $T(j+625)\equiv T(j)\pmod{625}$. Exactly 96,612 of the 200,000 index classes survive this necessary test.

For a surviving class the exact triangle is $T(200000q)+200000qr+T(r)$. The program concatenates decimal differences in four-digit groups, handling all boundaries explicitly. It next checks triangular residues modulo $7\cdot11\cdot13\cdot17$. Each prime is odd, so one complete period enumerates every triangular residue. For the final test it computes $8D+1$ in 128-bit unsigned arithmetic. A floating-point square-root estimate is adjusted using exact squared comparisons until it equals the integer square root. For the admitted domain $n\le1.5\cdot10^{12}$ the 64-bit within-block adjustment is below $3.1\cdot10^{17}$ and the full 128-bit discriminant is below $10^{25}$. The scan runs used fixed integral endpoints in this domain.

Both programs recovered four registered high positives. An instrumented version of the strided program separately evaluated a direct 128-bit digit-at-a-time transform for every surviving class in twenty disjoint intervals of 500001 indices, alongside a full run of the original scanner on each interval. The two executables gave exactly the same outputs on every interval.

## Replay

~~~sh
python3 verify.py
python3 ../../census/layer24-prefix/verify.py
python3 minimum_outside.py --prefix ../../census/layer24-prefix/coverage.json
~~~

To repeat every original scan, pass “--replay” to the verifier. To scan every interval with the other executable, add “--cross-check”. The certificate records the exact source SHA-256 digests. The adjacent “repdigit-neighborhoods” directory contains the wide enumerator and all earlier intervals. [Earlier immutable archive](https://github.com/tharunekam/math-work/tree/246de727a1bc68fe0fe227a2f6232efbca890367/research/math-fleet/workers/w125/growth/repdigit-neighborhoods)
