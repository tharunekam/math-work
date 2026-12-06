# First forty family members through \(10^{1500}\)

For the first forty triples in the [varying-parameter family](../b18-unit/ChangingFamily.md), this exact search lists every positive \(x\le10^{1500}\) making \((1+x)(1+bx)(1+cx)\) a square. It finds **161 positive inputs** counted across the 40 triples. Each has the four explicit marks; the only additional one is the published \(x=237629\) on \(n=1\).

| Parameter | Inputs covered | Additional positive inputs |
|---|---:|---|
| \(n=1\) | All heights by the [prior complete proof](../sadowski-special-fibers/PublishedExamples.md) | \(237629\) |
| \(n=2,3\) | All heights by the [second](ChangingN2.md) and [third](ChangingN3.md) certificates | None |
| \(4\le n\le40\) | \(1\le x\le10^{1500}\) | None |

Write \(B=3n,\ s=B^2,\ b=12n^2-1,\ M=B(s-4)\) and \(c=M^2b^3+3BM b^2+3(s-1)b+1\). The four universal marks are \(s-2B,s+2B,4s-7,(c-1-b)/b\). All positive square roots are in the [per-curve receipt](changing-first-40-certificate.json). The earlier [moving-family search](../b18-unit/ChangingPositive.md) used a bounded set of group words through \(n=1024\) and a selected square class across 200,000 parameters. The present finite-height enumeration permits every square class and every integer input in the stated range.

## Exhaustive search

For a positive solution put \(1+a_i x=d_i y_i^2\), with squarefree \(d_i>0\). Every prime in the product \(d_1d_2d_3\) occurs in precisely two of the \(d_i\). For a pair \(i,j\) to contain that prime, it must divide \(a_j-a_i\) and divide neither coefficient. Conversely, independently allowing each possible pair or no pair at each prime gives a superset of all twists. The verifier checks the complete factorizations of \(b-1,c-1,c-b\). It verifies large prime factors by recursively factoring \(p-1\) and checking Lucas witnesses. For every remaining class a single residue \(x\) must satisfy all three equations at each tested prime power.

For \(U=bx+(b+1)/2,\ K=(b-1)/2,\ D=b d_3\), the first two factors give \(U^2-DV^2=K^2\) with \(V\ge0\). If \(D\) is square, factor \(K^2=(U-\sqrt D\,V)(U+\sqrt D\,V)\). Otherwise for \(V>0\) set \(g=\gcd(U,V),m=(K/g)^2,C=V/g\). Primitivity gives \(\gcd(C,m)=1\). For some \(z^2\equiv D\pmod m\), the reduced fraction \((U/g-zC)/(mC)\) is within \(1/[C(U/g+C\sqrt D)]<1/(2C^2)\) of \((\sqrt D-z)/m\). It is a continued-fraction convergent. The case \(V=0\) gives \(U=K\) and cannot represent \(x\ge0\).

Enumerate the divisors \(g\mid K\) and all roots \(z\bmod m\). For \(x\le10^{1500}\) the convergent denominator satisfies
\[
 C\le\frac{b\,10^{1500}+(b+1)/2}{g\lfloor\sqrt D\rfloor}.
\]
The calculation follows each continued fraction past this denominator, tests its norm exactly, recovers integral \(x\), and takes the integer square root of the original three-factor product. This stops by the input bound even in fields with long fundamental periods.

| Verification count | Total |
|---|---:|
| Locally retained square-class triples | 4,440 |
| Continued-fraction lines | 25,928 |
| Convergents visited, including stopping terms | 74,642,573 |
| Positive-norm candidates in the input interval | 100,110 |
| Candidates yielding an integer \(x\) | 47,038 |

Candidates in the last two rows may recur in different twists or congruence lines. The solutions are deduplicated within each curve and include \(x=0\) as a separate control. Run the [verifier](changing-first-40.mjs) from this directory.

~~~sh
node changing-first-40.mjs
~~~
