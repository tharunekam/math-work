# The 24-digit layer near repeated leading digits

Across **19,915,959,382 distinct new triangular input indices**, the searches in this archive found zero members of A087597. Together with the earlier neighborhood archive this determines the low-output part of the 24-digit layer completely.

**Every 24-digit A087597 member has output index at least 44,721,359,551 and output triangle at least 1,000,000,000,067,270,140,576.** This lower bound does not establish existence at this length.

The first three digits of a 24-digit input must be identical if its adjacent-digit transform is below $10^{21}$. For each $b=1,\ldots,9$ all such inputs belong to the closed integer interval from $111b\,10^{21}$ to $(111b+1)10^{21}-1$. Integer square roots give the exact first and last triangular indices. Across these nine intervals there are 9,975,959,939 triangular inputs. The previous and new scans together cover them all. Each original interval remains separated in the certificate, and the verifier checks that its indices are disjoint from every earlier interval.

For the stronger bound above, “minimum_outside.py” determines the exact smallest $D(T(n))$ over the remaining input indices. This value is 1,000,000,000,056,124,881,721, attained at $n=473755680118$. The algorithm keeps the exact possible index interval for every current decimal prefix of $T(n)$. The differences supplied by the fixed prefix, followed by zero digits, give a lower bound for every completion. Each accepted child appends one possible next digit, and exact square roots intersect the corresponding number interval with the parent index interval. Short intervals are checked by direct arithmetic. Once the smallest pending lower bound reaches the best attained value, the minimum is proved. This run expanded 92 prefixes and evaluated 6646 leaf indices directly. Rounding the resulting bound up to the next triangular output gives the stated conclusion.

## Enumerators

The 87 new intervals are split by method. Twelve intervals, totaling 2,000,000,004 input indices, used the previous wide C++ enumerator. The other 75 intervals, totaling 17,915,959,378 indices, used the strided C++ enumerator in this directory. Reported positives, when present, are replayed by both C++ executables and a separate arbitrary-precision decimal-string calculation.

The strided enumerator first writes $n=200000q+r$. Since both $T(200000q)$ and $200000qr$ are multiples of 100000, the last five digits of $T(n)$ coincide with those of $T(r)$, including zero padding. The last four adjacent differences therefore depend only on $r$. If they are not a triangular residue modulo 625, the whole transform cannot be triangular. All triangular residues are included because $T(j+625)\equiv T(j)\pmod{625}$. Exactly 96,612 of the 200,000 index classes survive this necessary test.

For a surviving class the exact triangle is $T(200000q)+200000qr+T(r)$. The program concatenates decimal differences in four-digit groups, handling all boundaries explicitly. It next checks triangular residues modulo $7\cdot11\cdot13\cdot17$. Each prime is odd, so one complete period enumerates every triangular residue. For the final test it computes $8D+1$ in 128-bit unsigned arithmetic. A floating-point square-root estimate is adjusted using exact squared comparisons until it equals the integer square root. For the admitted domain $n\le1.5\cdot10^{12}$ the 64-bit within-block adjustment is below $3.1\cdot10^{17}$ and the full 128-bit discriminant is below $10^{25}$. The scan runs used fixed integral endpoints in this domain.

Both programs recovered four registered high positives. An instrumented version of the strided program separately evaluated a direct 128-bit digit-at-a-time transform for every surviving class in twenty disjoint intervals of 500001 indices, alongside a full run of the original scanner on each interval. The two executables gave exactly the same outputs on every interval.

## Replay

~~~sh
python3 verify.py
python3 minimum_outside.py
~~~

To repeat every original scan, pass “--replay” to the verifier. To scan every interval with the other executable, add “--cross-check”. The certificate records the exact source SHA-256 digests. The adjacent “repdigit-neighborhoods” directory contains the wide enumerator and all earlier intervals. [Earlier immutable archive](https://github.com/tharunekam/math-work/tree/246de727a1bc68fe0fe227a2f6232efbca890367/research/math-fleet/workers/w125/growth/repdigit-neighborhoods)
