# Complete classification on twenty-one cubic rays

For all coprime positive $a,b$ with $a+b\le8$ and for **every** positive scale $t$, the cubic exponent $d_t=1+2^{at}+2^{(a+b)t}$ has a six-input derivative in every sufficiently large binary field, with the sole exception $d_1=13$ for $(a,b)=(2,1)$. These are whole families in which both bit gaps grow without bound. The explicit sufficient field condition is $2^{m/2}\ge2(d_t-3)^2(d_t-5)+9$.

For each orientation use the normalized cubic at scales $-1,1$ as the two seeds in [the general transfer](AFFINE-CUBIC-LINES.md). When the two seeds include $13$, use $1,3$ in the $(1,2)$ orientation, giving $11$ and $521$, and use $-3,-1$ in the reversed orientation, giving the same normalized exponents. The center of these consecutive odd scales is then $2$ or $-2$. A power with signed positions is interpreted modulo the degree of a finite test field, with an output Frobenius moving its lowest position to zero. Every actual exponent in the conclusion has positive gaps.

| Primitive gaps (both orders when different) | Exceptional primes | Largest Pell index | Residual scales in the two orders |
|---|---|---:|---:|
| 1, 1 | 2, 5 | 9 | 3 |
| 1, 2 | 2, 3, 5, 7 | 8749 | 32 and 27 |
| 1, 3 | 2, 3, 5, 7 | 8749 | 30 and 30 |
| 1, 4 | 2, 5, 7, 11 | 351 | 9 and 9 |
| 2, 3 | 2, 3, 5 | 161 | 14 and 14 |
| 1, 5 | 2, 3, 5, 13 | 1351 | 23 and 23 |
| 1, 6 | 2, 3, 5, 7, 11 | 19601 | 50 and 50 |
| 2, 5 | 2, 5, 7 | 99 | 6 and 6 |
| 3, 4 | 2, 3, 5, 7 | 8749 | 30 and 30 |
| 1, 7 | 2, 5, 7, 13, 17 | 1665 | 13 and 13 |
| 3, 5 | 2, 3, 5, 7 | 8749 | 30 and 30 |

In the equal-gap family the only Pell indices are 3 and 9. The input certificates for scales 1, 3 and 9 lie in degrees 3, 11 and 7. The other scales transfer immediately from the exponent seven. The remaining rows use the same test, recording every seed specialization below its Hasse threshold, all squarefree Pell radicands, and all residual scales. The verifier recalculates the Pell indices and field arithmetic independently. The complete set of 21 ordered rays uses 472 residual scale certificates and 357 seed certificates counted across orientations, totaling 4,974 physical input checks. The reflected rows share seed data, so this last count includes repeated checks explicitly.

Run `python3 verify-rays.py` from this directory. The shared field and Pell routines are in `verify.py`.
