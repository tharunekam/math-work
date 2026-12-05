# Stability of the two finite affine-graph certificates

Fix either archived integer packet. In a field K choose nonzero G,A and any B. The score is the largest number of retained input marks x with pairwise distinct labels Ax+B and Gˣ=Ax+B, interpreting integers through the canonical map to K. The maximizing graph is unchanged after **85 arbitrary mark replacements in H10** or **3,530 in H15**. Parameters in a larger field that give the same graph over the embedded prime field describe the same optimizer. These are guaranteed radii. Their optimal values are open here.

| Packet | Marks | Archived optimum | Upper bound for every different graph | Four-mark identities | Blocks and caps |
| --- | ---: | ---: | ---: | ---: | --- |
| H10 | 1,025 | 991 | 820 | 209 | One block of 209 has cap 4 |
| H15 | 32,769 | 32,527 | 25,466 | 7,480 | 59 blocks of at most 128 have cap 3 |

The earlier comparison over the respective prime fields gives 333 and 2,973 for the second-best primitive graphs. The bounds above apply over all fields. They use the same Ruzsa–Welch graphs and the same fixed-prime calculation. [Original optimality and references](PACKET-OPTIMALITY.md) · [Earlier six-mark certificate and field descent](PACKET-PRIMES.md)

## The identity

Take four distinct integer marks x,z,y,w satisfying d=x−z>0 and w−y=2d. The two triples (x,x,y) and (z,z,w) have equal sum. If all four marks satisfy the graph equation, put t=B/A and multiply their defining equations according to these triples. Cancelling A³ gives (x+t)²(y+t)=(z+t)²(w+t). The difference between the left and right polynomials is

    d · [(d+2(y−z))t + (2z+d)y−2z²].

In a field of positive characteristic, the image of d is nonzero because the two selected marks x and z have distinct affine labels. The same conclusion holds in characteristic zero. Every intact row therefore gives an integer linear form at+b vanishing in K. Repeated summands are essential here. They allow one row to use only four distinct marks.

## Checking incompatible characteristics

Write n for the number of input marks, r for the number of rows, p₀ for the archived prime and L=n−r. The listed rows use disjoint input indices. Any score k leaves at least r−(n−k) rows intact. If K has characteristic p≤L, at most p distinct affine labels of integer marks are available. Consider p>L with p different from p₀. Divide each row's integer coefficients by their greatest common divisor after checking that every prime divisor removed is at most L or equals p₀. This leaves an equivalent equation in K.

Two intact rows force p to divide their coefficient determinant. All within-block determinants are nonzero integers. Remove all factors of p₀. For an anchored subset of rows to survive, the gcd of the remaining determinants from its earliest row to each of the others must exceed L. The checker searches all such subsets within each block. It may retain a composite gcd with no prime divisor above L, which can only increase its bound. In characteristic zero, nonzero determinants permit at most one intact row per block. Thus in all competing characteristics k≤n−r+Σ(block caps), as displayed.

## Identifying competitors in the archived characteristic

A score above the displayed bound leaves an intact row. The raw linear slope of every row is nonzero modulo p₀, and its equation already holds at the archived rotation. Hence t is this rotation in the prime subfield. For any retained x,y, the ratio Gˣ/Gʸ=(x+t)/(y+t) lies in its multiplicative group. If a prime ℓ divided every nonzero difference of retained marks, it would divide the gcd of the differences within an intact row. Factoring all such row gcds gives 10 possible primes in H10 and 33 in H15. At these primes the largest number of *all* input marks in any one residue class is 521 or 16,406, respectively. Both are smaller than the assumed score. The gcd of all retained differences is therefore one.

Bézout now gives G^(p₀−1)=1. The p₀−1 roots in the prime subfield exhaust the roots of this polynomial in K. The equation at a retained mark puts A there as well, since x+t≠0, and then B=At lies there. The order of G is at least the score and exceeds (p₀−1)/2, so G is primitive. The earlier fixed-prime runner-up bound implies that only the archived graph has a score this high. Replacing m marks changes each graph's score by at most m. The original score gaps of at least 171 and 7,061 give the stated radii.

## Replay

The certificate records only input indices in the order x,z,y,w. The checker authenticates the two input JSON files, checks all 7,689 identities and their coefficient normalizations, enumerates the determinant bounds, and counts every residue class needed for descent. To reproduce the exact receipt, pass the original packet paths in the displayed order.

    python3 check_four_mark_fingerprints.py H10.json H15.json four-mark-identities.json

The rows were obtained by taking regular pairs and looking up the potential lift of the doubled difference in the archived field decoder. Verification uses exact integer arithmetic and does not depend on that search. The new four-point Lean calculation is a separate research draft. [Certificate](four-mark-identities.json) · [Verifier](check_four_mark_fingerprints.py) · [Numerical receipt](four-mark-results.json)

The narrower original 32-row blocks admit an additional independent check. Direct inspection of 30,440 three-row subsets and 92 surviving four-row candidates in H10 capped five blocks at three and two blocks at two. In H15 the same calculation examined 1,157,704 three-row subsets and 77 four-row candidates. It capped 16 blocks at three and 218 blocks at two.

A second reader also checked the reported wider blocks by direct subset enumeration. H10 required 1,499,784 tests on three-row subsets, 37,113 on surviving four-row candidates and 713 on surviving five-row candidates. H15 required 19,827,528 three-row tests and 9,844 on surviving four-row candidates. The two block caps were reproduced independently.

The same 85 and 3,530 replacement guarantees hold when all integer lifts count. A separate check treats small characteristics and differences that vanish in the field. [All-lifts theorem and replay](RAW-FOUR-MARK-STABILITY.md)
