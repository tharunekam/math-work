# High-rank mixed squarefree periods on the complete nine-coordinate system

Let P={7,11,13,17,19,23,29,31}. Allow every Fibonacci state period dividing 6·product(P), all eight mixed pair links 6·37·q for q in P, and every pure period dividing 6·37^e. Simultaneously allow *all* 37-containing first-layer supports having at least six core primes. There are 37 new supports, distributed as 28 with six core primes, eight with seven and one with eight. Each support includes both modes with state period 2m·37·product(S), m=1,3, and all its actual characteristics. For both input parities every arbitrary set of forbidden prime residues leaves eligible index pairs. For odd input the cutoff improves to five core primes, giving 93 new supports. One may also add any one of the 56 supports of the next lower rank under even parity, or any 20 of the 70 supports of the next lower rank under odd parity.

These first-layer interactions also coexist with infinite families of higher mixed 37-power supports. Each row below is one simultaneous guarantee. The eight-number vector gives the starting exponent of 37 for the higher-power family by number of core primes. The minimum surviving fraction refers to the model before adding optional previous-rank supports. All listed decimals are rounded downward.

| Input parity | Higher mixed powers | All first-layer supports from core rank | Number of such supports | Arbitrary extra supports of previous rank | Surviving fraction |
| --- | --- | ---: | ---: | ---: | ---: |
| even | pure tower and low pairs | 6 | 37 | 1 | 0.000874 |
| even | 5,9,11,15,17,18,19,19 | 8 | 1 | 3 | 0.000221 |
| even | 5,9,12,14,16,18,19,19 | 8 | 1 | 6 | 0.000378 |
| even | 6,9,12,15,17,18,18,18 | 8 | 1 | 5 | 0.000312 |
| even | 5,9,12,15,17,18,19,19 | 7 | 9 | 3 | 0.000717 |
| odd | pure tower and low pairs | 5 | 93 | 20 | 0.035091 |
| odd | 5,9,11,15,17,18,19,19 | 7 | 9 | 17 | 0.002639 |
| odd | 5,9,12,14,16,18,19,19 | 6 | 37 | 0 | 0.000659 |
| odd | 6,9,12,15,17,18,18,18 | 7 | 9 | 27 | 0.003622 |
| odd | 5,9,12,15,17,18,19,19 | 6 | 37 | 16 | 0.008905 |

## Proof

Fix the even squared-index phase appropriate to the input parity and retain the two admissible ordinary phases. In each ordinary phase take an arbitrary product of singleton-safe core sets having the fixed certified coordinate widths. The complete eight-coordinate theorem supplies a combined core survivor count A. For every surviving core tuple the 37-adic argument supplies a uniform external survivor fraction u across both indices, using either just the pure tower and low pair links or one of the four full mixed high-power estimates. Thus there are at least 1369·A·u first-layer pairs in units of one first-layer lift. If the actual largest exponent is E, multiply this expression and all subsequent charges by 37^(2(E−1)). This accounts for the high-power restrictions exactly in the inequality even when two events use different levels.

For a new support {37}∪S with |S|≥2, all its first-layer bad points on the two sides lie beneath the previously certified upper convex chain of count pairs (x,y). Multiply x and y by the exact numbers W_0 and W_1 of complementary safe core choices. The largest value of xW_0+yW_1 occurs at a vertex. The resulting integer charge bounds the event on the entire restricted grid, including the previously surviving subset. Its two indices already include the 37 coordinates, so no additional factor of 1369 is charged. Sum these ceilings for the new supports. No independence between different supports, or between low and high exponents, is required. The program computes all complementary widths both by direct multiplication and by exact division into the whole core width.

For each input parity and choice of u, the verifier finds the first whole rank with a strictly positive remainder. To allow *arbitrary* previous-rank supports, it deducts their charges in descending order. To certify particular larger collections it also deducts from the smallest charges first and records their exact masks. This is a worst-case guarantee over all forbidden residues and all finite collections of characteristics of the listed periods. The full nine-coordinate squarefree universe includes other low mixed supports and remains open.

For an even fixed modulus supported on the indicated odd characteristics, the suitable parity result gives local admissibility in every class of that parity. For all classes one can use the smaller common family. Existing fixed-progression results then produce a positive-density set of genuine prime representations in each such class, with minimum witness height at least a constant times the square root of the logarithm. This statement does not establish a prime representation for every individual integer.

Run `node nine-high-rank-mixed-links.js` for the two exact computations and their rational margins. The finite-support geometry replays with replay-nine-squarefree-subsets.js. The two conditional external inputs replay with verify-all-eight-links-to-37.js and mixed-37-exponent-frontier.js.
