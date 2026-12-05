# Lower-left residue classes at the change of sign

For even n>2, partition Q=SL₂(ℤ/n)/{±I} by the pair {c,−c}, where c is the lower-left matrix entry. Both left and right multiplication by T preserve c. On every right T-cycle within a class, distances to the identity rise or fall by one. A strict translation maximum at height d+1 is exactly a single missing position between two members of B_d on its cycle. A strict translation minimum at d+1 must enter across its S edge; its two T-neighbours are outside B_d. Conversely a new S-entry with both translation neighbours outside B_d is a strict translation minimum. Thus the two counts compare genuinely different growth mechanisms on a primitive-column fibre.

The exact quotient enumerator enumerated all matrices for n=4,6,8,12,18,26,32,40,64,80,96,128,194 and classified each vertex by both incident T directions. Its word distances use the W03 reviewed matrix-coordinate neighbours. It independently checks reachability, group order, column counts and every translation height change. At the critical radii, the count of minima minus maxima exhibits cancellations even between different lower-left gcd classes.

| n | d | size of sphere | minima | maxima | net | sum of positive nets over sign classes | sum of negative nets |
|---|---|---|---|---|---|---|---|
| 40 | 17 | 2,523 | 336 | 353 | −17 | 108 | −125 |
| 40 | 18 | 2,406 | 280 | 380 | −100 | 58 | −158 |
| 128 | 25 | 128,743 | 18,630 | 19,841 | −1,211 | 1,472 | −2,683 |
| 194 | 28 | 438,006 | 62,730 | 74,054 | −11,324 | 872 | −12,196 |
| 194 | 34 | 850 | 32 | 486 | −454 | 8 | −462 |

At n=40,d=17 the nets in the gcd classes 1,2,4,5,8,10,20,40 respectively are −13,14,4,−36,−8,22,−8,8. At n=128,d=25 the unit class is −1,453 while the union of the nonunit classes is +242. In particular, imposing a nonpositive sign on each gcd class from the aggregate change of sign, or even a separate sign on the unit and nonunit regions, would rule out genuine examples. At n=194,d=28 every gcd class is negative even though some individual signed lower-left classes are positive. The comparison sums over all classes in the native theorem.

To reproduce, use the unmodified `quotient_index.hpp` from the W03 path `research/math-fleet/workers/w03/runs/20261203T1025Z-mo515077/tail-diagnostic/quotient_index.hpp` at 277cef904c4ba684cc930a297acf6683f4d8746f (SHA-256 8987a166bc2ff43e974d5ddd005b75fb1987f24d7fb6991870344de0e3099c95). Compile the accompanying `sheets.cpp` with `c++ -O3 -std=c++17 -Wall -Wextra`. Run the executable on the 13 moduli listed above, in order. The output columns are n, min(c,−c mod n), d, sphere size, strict minima and strict maxima. The 121,453 output bytes have SHA-256 29254b53a02fbccf2013d193e8e5531495dbe44b3ca0849fc0df1d5bdb5bc031. An independently instrumented copy of the index, which read c directly from the actual stored column rather than reconstructing the column order, gave byte-identical complete output.
