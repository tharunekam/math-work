# Two square-ratio coefficients in MO511399

Let the first two coefficients be gp² and gq² with 1 ≤ p < q, gcd(p,q)=1 and g positive. If their product at a positive input x equals y², put M=2p²q²gx+p²+q² and N=2pqy. Then (M−N)(M+N)=(q²−p²)². Both factors are positive. Consequently

    4p²q²gx + 2(p²+q²) ≤ (q²−p²)²+1.

The Lean source proves these two universal identities and inequalities over the integers. For g=1, enumerate the smaller positive divisor k=M−N of (q²−p²)². For positive x one has k<(q−p)². Indeed the sum of the two factors strictly exceeds its value at x=0, and for a fixed product the smaller positive factor then strictly decreases. Also k is congruent to p²+q² modulo 2pq. With h=(q²−p²)²/k, the ordinates and inputs are given by y=(h−k)/(4pq) and x=(k+h−2(p²+q²))/(4p²q²). Keeping precisely the positive integer candidates completes the enumeration with no upper cutoff on x.

| Primitive parameter pairs | No input | One input | Two inputs | At least three |
| --- | ---: | ---: | ---: | ---: |
| p=1, 2≤q≤5,000,000 | 1,249,429 | 3,750,425 | 145 | 0 |
| 1≤p≤48, p<q≤50,000 | 1,432,667 | 37,587 | 30 | 0 |

The second census includes an overlapping p=1 row. All its two-input rows also occur in the first census. Each statistic concerns square products of the specified two factors. Independent Python factorization agreed on all 22,354 coprime pairs with p≤12 and q≤3,000. Exhaustive direct integer square roots agreed on all 672 pairs tested with p≤12 and q≤96.

## Completing the triples

For each of the 145 distinct two-input pairs, take its complete input set {r,s}. A scale g retains both exactly if g divides gcd(r,s). For each such g let u=r/g and v=s/g. Enumerate c≤10¹¹ subject to cu+1=A² and cv+1=B² by enumerating every A≥2 with A²≡1 mod u and checking B by exact integer square root. The restriction gcd(g,c)=1 selects primitive coefficient triples. Sorting the distinct positive coefficients and merging equal triples leaves 31 curves from 220 normalization cases.

All 31 were projected separately through x≤10¹⁵⁰ with the existing fleet generalized-Pell program. Every projection completed within its budget and recovered exactly its two input values. The script independently multiplies the full cubic and squares every reported ordinate. This finite projection addresses all ways the cubic can be square on these individual models. The original existence question remains open.

To reproduce, compile census.cpp with g++ -std=c++17 -O3 -Wall -Wextra -Werror. Run the resulting program with "1 5000000" and "48 50000"; it writes multiple-input pairs to stdout and histograms to stderr. Then run "python lift.py 100000000000 extended.tsv rectangle.tsv" and "python project.py PATH_TO_PELL_HELPERS extended-lifts.jsonl 150 20000 45 2". See receipt.json for exact file hashes, checker output and compiler version. The projection prerequisites are archived verbatim for reproducibility.
