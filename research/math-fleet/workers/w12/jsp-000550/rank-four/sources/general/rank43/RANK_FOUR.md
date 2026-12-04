# The elliptic curve for ratio 4/3 has exact rank four

The four explicit points P,H,R,S on the original E43 model have independent images in the four-dimensional 2-Selmer space proved in SELMER.md. P,H are fixed by the square-root and halving choices in saturate.gp. R is the small-model point found in the c/rank-support search. S was found by a lattice search on a missing 2-covering. Its abscissa and ordinate in PARI's integral basis of the original degree-six field are

    [260457120, 55258200, −519327936, 457520400, 43156800, 116727480]
    [7091132054256, 10975328035056, −34237435941216, 28836260757792, 2069694848736, 5078339656272].

The program rankfour.gp also gives S in the rational power basis, verifies all four original curve equations, and checks their Kummer masks against the frozen Selmer computation.

| Point | Mask | Coordinates in the four-dimensional Selmer basis |
|---|---:|---|
| P | 575536378881 | (0,1,0,0) |
| H | 1460295566336 | (1,0,1,0) |
| R | 2800318678153 | (0,1,0,1) |
| S | 3272775828481 | (1,1,0,1) |

The matrix has rank four. The elliptic curve has trivial rational two-torsion, so these four classes give Mordell–Weil rank four and two-primary saturation modulo doubling. This determines the rank without asserting that these particular points are a full integral Mordell–Weil basis at odd primes.

There is also a short lower-bound check independent of the degree-18 calculation. At the two indicated degree-one primes over 29 and 67 the square character of x−r is defined and nonzero for all four abscissas and r is a simple root of the reduced cubic.

| Rational prime | PARI prime-ideal index | Root r | Character bits on P,H,R,S |
|---:|---:|---:|---|
| 29 | 1 | 19 | (1,0,0,1) |
| 29 | 2 | 23 | (0,0,0,1) |
| 67 | 1 | 2 | (0,1,1,1) |
| 67 | 2 | 29 | (0,0,1,1) |

Their rank is four. The sign at a simple root gives a character on the reduced elliptic curve modulo doubling. A relation modulo rational torsion would therefore have all four coefficients even, since rational torsion has odd order. Repeated halving gives independence modulo torsion. To reproduce this short certificate from the general directory, run

    gp -q -s 512M norm43_field.gp norm43_elliptic.gp rank43/saturate.gp rank43/rankfour_characters.gp

For the independent full Kummer masks, append rank43/rankfour.gp to the final command in SELMER.md. Its output gives both original integral-basis coordinates for every point, allowing a replay without the search code. The frozen Selmer inputs and upper bound remain as documented in SELMER_MANIFEST.sha256.

The arithmetic in this file proves rank four for the single curve attached to length five and coefficient ratio 4/3. The separate 449-adic rational-coordinate analysis and the check of integral lifts are necessary for its application to the original LCM statement.
