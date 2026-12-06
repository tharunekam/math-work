# Six complete positive-input fibers from rational rotations

For each primitive positive triple in the table, these are all positive integer x for which (1+ax)(1+bx)(1+cx) is a square. Each row gives the positive square root as well as x. The negative square root follows by sign. At x=0 every curve also has ordinate ±1.

| Coefficients | Locally viable classes | All positive (x,y) |
|---|---:|---|
| 1, 161, 1680 | 2 | (1, 738), (3, 3124), (17, 37518), (120, 686521) |
| 1, 21, 703 | 4 | (1, 176), (8, 2925), (23464, 436716995), (103040, 4018817601) |
| 2, 65, 10857 | 3 | (7, 22800), (40, 302481), (83, 901132), (264, 5101009) |
| 1, 91, 134135 | 8 | (1, 4968), (360, 23897611), (1473, 197580856), (3024120, 18373434951629) |
| 1, 110, 5227531 | 4 | (4, 214725), (360, 164023561), (528, 291212591), (47522, 248422728183) |
| 1, 826, 2588685 | 12 | (5, 566406), (1368, 2340548479), (3133, 8110350106), (13224, 70321856575) |

These curves arose in RationalPellRotations.md. Their earlier complete interval checks through 10¹⁵⁰⁰ supplied the expected points. Here we ran the repository's genericCover entry point separately on each triple. Its binary Pell orbits, complete enumeration of squarefree classes, effective bounds for linear forms in logarithms and exponent sieves apply at all heights. It recomputes the positive cubic ordinate on every reconstructed abscissa. Across the six fibers there are 33 viable classes, with 26 paired computations and 7 single-orbit exponent sieves. The paired branches check 2,782 orbit pairs. The JSON records each class, the selected method, its work counters and all 24 ordinates.

Run `node verify-rational-rotation-complete.mjs` in this directory. The entry point independently recomputes all six reports from their coefficients and compares every class and ordinate with the receipt. The solver and supporting bounds are the existing [generic norm cover](../sadowski-special-fibers/verify_generic_norm_cover.mjs) and [paired-fiber reduction](../projective-grids/complete-three-fibers.mjs).
