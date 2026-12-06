# Simultaneous rank zero for eleven explicit quadratic twists

Put d=29,848,893,485 = 5 × 5,969,778,697. All eleven elliptic curves Y²=Z(Z−dp)(Z−dq), for the primitive branch shapes of the eleven catalogued five-input triples, have Mordell–Weil rank zero. None of their rational isogeny classes admits a positive integral triple with a square-producing positive input. The assertion follows from full two-descent. It holds for every prime ℓ in 48 explicitly computable quadratic-character patterns with d=5ℓ. These patterns have relative natural density **3/2³¹ among primes**. The squarefree-parameter density proved previously concerns a different population. [Eleven shapes and their torsion and isogenies](../nine-marked-quadratic-twists/TwistSigns.md) · [Earlier joint density](../nine-marked-quadratic-twists/AllPositiveSquarefreeTwists.md)

For d=ℓ with ℓ prime outside the fixed bad support, the two-Selmer bound proves rank zero for at most nine of these eleven curves simultaneously. Exactly 2710 patterns attain nine, of relative prime density 2710/2³⁵. The least admissible prime attaining nine is 60,209,957. The other two bounds in shape order are 3 and 2. For d=5ℓ the least admissible prime attaining eleven is 5,969,778,697. Both primes pass trial division through their square roots. The independent two-descent recomputes all 22 ranks or bounds at these examples from local points. A positive bound permits actual rank zero.

| Number certified rank zero | Signatures for d=ℓ | Signatures for d=5ℓ |
|---:|---:|---:|
| 0 | 13443619000 | 7440145024 |
| 1 | 10896904002 | 10726851656 |
| 2 | 6301022556 | 8889336184 |
| 3 | 2713472708 | 4872122112 |
| 4 | 811135196 | 1846649552 |
| 5 | 167643656 | 484972704 |
| 6 | 23661972 | 87587392 |
| 7 | 2161500 | 11044304 |
| 8 | 115068 | 969136 |
| 9 | 2710 | 57880 |
| 10 | 0 | 2376 |
| 11 | 0 | 48 |

## Why finitely many signatures classify infinitely many primes

Fix a positive base b equal to 1 or 5 and write P=bp, Q=bq. The 33 odd primes in the union of the bad supports, together with the class of ℓ modulo 8, determine a signature of 35 bits. Throughout, ℓ is a prime coprime to twice the product of the fixed odd primes. For each odd fixed prime s the corresponding sign is the quadratic character (ℓ/s). At any fixed bad prime the local image for the twist by ℓ depends only on its local square class. Replacing ℓ by a representative of that class rescales the abscissas by a local square and preserves the Kummer pairs. Find local abscissas with locally square product until the exact local image cardinality is reached, eight at two and four at odd primes. The real place forces the first squareclass positive. Outside ℓ and the fixed bad primes the classes supported on this set satisfy the unramified condition. [Two-descent verifier](../five-mark-1-2-53/split-descent.mjs)

At the moving prime ℓ use the two classes of a point's abscissa and its difference from ℓP. At a branch point use the product of the other two differences for a vanishing factor. The two torsion points at 0 and ℓP have pairs (PQ,−ℓP) and (ℓP,P(P−Q)) modulo squares. Their valuation-parity pairs are (0,1) and (1,0). Consequently they generate the full local image of order four. The unit characters of all fixed global generators at ℓ follow from quadratic reciprocity and the supplementary laws at −1 and 2. The appended global generator ℓ has valuation one and unit part one. Imposing these linear conditions and subtracting the two rational torsion dimensions gives the bound. Dirichlet's theorem on primes in arithmetic progressions and the Chinese remainder theorem give each of the 2³⁵ signatures the same prime density.

Twelve odd primes occur on two or more shapes. Enumerate their 4096 sign patterns for each odd class modulo eight. Conditional on these signs, all other primes occur on just one shape. For each shape count private assignments certifying rank zero and private assignments giving a positive bound. Multiplication of the eleven linear counting polynomials gives the complete frequency table. The coefficients sum to 2³⁵ independently for each base. Expanding the maximal cases gives the exact sign masks in the ledger. The prime minimum calculation checks the compatible residue classes modulo 120120 in ascending order, tests every remaining quadratic character and tests primality. The finite census through 4096 independently checks the signature bounds for each admissible prime in that range for both bases where the twist lies within the census. [Finite census](../twist-selmer-4096/README.md)

Run `node verify.mjs` to reconstruct the tables, the extremal masks, the least primes and the independent local checks. The prime density concerns the explicit two-descent obstruction. The original six-input existence question remains open.
