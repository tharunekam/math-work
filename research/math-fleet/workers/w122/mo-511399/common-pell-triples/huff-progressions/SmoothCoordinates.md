# Smooth reciprocal coordinates and exact positive origins

For each prime-exponent ceiling M below, the producer considers every coprime pair u,v with uv dividing M, and similarly every r,s. This covers all systems with gcd(K,V) dividing M and also systems whose presentation products contain primes not used in the ratio numerators or denominators. Within squarefree kernels κ=sf(uv), ν=sf(rs), group comparisons use the exact parameter √(uv/κ)(r−s)/[√(rs/ν)(u+v)]. Rows include the possible self-paired source origin, while the threshold counts strictly proper pairs on both sides.

The producer uses a prime residue to identify buckets that could contain five equal proper rows. It checks invertibility of every denominator and trial-divides the chosen modulus. In candidate buckets every rational equality is recomputed with GMP. The existing reciprocal.mjs realization then finds the primitive common model, tests every named origin and abscissa by exact division, and recomputes original square ordinates. The four searches completed 1,215,025,124 kernel-pair comparisons. The boxes overlap.

| Prime-exponent ceiling | Comparisons | Systems with at least five proper orbits | Most positive original inputs |
|---|---:|---:|---:|
| 2¹⁰ 3⁶ 5³ 7² 11 | 205,420,556 | 251 | 2 |
| 2⁷ 3⁴ 5² 7·11·13 | 83,037,656 | 204 | 1 |
| Product of the first ten primes | 837,755,136 | 10 | 0 |
| 2·3·5·7·11·13·29·37·113 | 88,811,776 | 0 | — |

In the first box the only chart with two positive inputs is (1,7,22), with (x,y)=(2,45),(17,900), recovered from the six-proper-orbit system at K=104544000,V=11880000. The same system produces (5,21,33) at (3,320). Ten squarefree-kernel systems in the third box each have five proper orbits; none of their named origins has a positive integral input. A sixth positive input would require at least six proper orbits plus its named source origin. Thus these finite searches give complete exclusions within all four prescribed coordinate-product ceilings.

Build with g++ -std=c++17 -O3 smooth-huff.cpp -lgmpxx -lgmp -o smooth-huff. For example run ./smooth-huff 5 2^10 3^6 5^3 7^2 11^1 > box.tsv, followed by node smooth-origins.mjs box.tsv box.json in the huff-progressions directory. The other three ceilings use the same syntax. The result file lists the complete orbit and mark histograms and every returned chart on each system whose best chart has at least two marks.
