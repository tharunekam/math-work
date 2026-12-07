# Sharp small-gap terminal populations

Over every modulus n≥1341, the only level at which two opposite terminal split sites have projective right distance below 50 is n=1805, where that distance is 49. Among all terminal spheres with opposite distance at most 50, the smallest possible terminal population is 20 and the smallest possible preceding population is 348. The same level n=1822 attains both minima, with opposite distance exactly 50.

The radius-50 halfword census reduces all such configurations to twenty candidate pairs at nineteen moduli. For each proposed full diameter D the only possible absolute split exponents are D−2 and D−1. Use their actual positive and negative signed lengths to keep exactly the exponents whose positive sign has smaller length and whose negative sign attains D. Every opposite gap is now the sum of two retained absolute exponents. The stored radius-50 power table determines each gap exactly through 50. The verifier writes 51 for longer distances.

Before deciding their full diameters, only n=1511 and n=1805 can have a gap below 50. The former requires D=51, whereas its full diameter is 52. At 1805 the 49-step gap is genuine. Its two integral lifts and 49,152 signed shortest strings per central sign are given in sharp-opposite-terminal-distance-49.md.

Every candidate except n=1822 already has at least 348 signed predecessors by the circle and rotation bounds in opposite-terminal-splits-through-50.md. Among those records, only n=1653 and n=1886 can have fewer than twenty terminal matrices by the circle count. The split-torus midpoint test finds a diagonal matrix outside the proposed ball in each: parameter 115 at cap 52 for 1653, and parameter 737 at cap 53 for 1886. Neither candidate diameter is the full one.

At n=1822 the complete spectrum includes all 4,536,342,720 signed matrices. The unique peak is 746,338,832 at radius 42. The last five ranks are 18,342, 6,654, 2,038, 348 and 20, with D=53. Sixteen terminal matrices are signed translations, with −T^51 and −T^(−51) the two splits. The other four are [1,0;911,1], [910,911;911,910], [912,911;911,912] and [1821,0;911,1821]. The gap exponent 102 has projective distance exactly 50.

Run `node verify-sharp-small-gap-terminal-populations.cjs` to reproduce the nineteen lists of eligible exponents and verify the unique 49-step level and the two sharp population bounds. The general diagonal and antidiagonal verifier is torus-and-antidiagonal-distances.cjs.
