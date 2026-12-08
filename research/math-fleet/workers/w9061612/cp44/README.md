# One four-point obstruction for the second unary word

W05 checkpoint 40 retained one assignment for the word `0220200220220`, with marked sites `[0,1,2,3,4]` and mask 19. It assigns ranks `[8,2,3,7,6]` to the five known squared lengths. Four distinct sites in the plane force the determinant of the Gram matrix of their three displacement vectors to vanish. This gives a contradiction on sites 0, 1, 6 and 8.

Write (c) for the cosine of the unary angle. The known lengths in rank order 8, 2, 3, 7 and 6 are (1), (2-2c), (8c^2(1-c)), ((2c-1)^2), and (16c^4-16c^3-4c^2+4c+1). Rank 7 is smaller than 8, so (0<c<1). Rank 2 is smaller than 3, which implies (c>1/2). Rank 3 is smaller than 6, giving ((2c-1)(8c^3-6c-1)>0). The cubic is increasing above (1/2) and negative at (15/17). Hence (15/17<c<1).

Let (z) denote the squared distance of rank 1. Use (c=(15+17t)/(17+17t)) and (z=(2-2c)u/(1+u)), where (t,u>0). These substitutions cover the entire allowed range. The six squared lengths for the selected quadruple then have a common positive denominator. After multiplying every Gram-matrix entry by that denominator, each of the four permitted rank tuples gives a polynomial with 44 nonzero coefficients, all negative. Each determinant is strictly negative, contrary to planarity.

The verifier reads both predecessor sources by their Git blob hashes, reconstructs all 26 within-component distances, extracts the permitted ranks for the six edges, and checks every coefficient using integer arithmetic in SymPy.

```sh
python research/math-fleet/workers/w9061612/cp44/verify_word.py
```

This excludes the entire CP40 row under its inherited 18-site, 13-diameter-endpoint assumptions. The full Erdős 1082(i) theorem concerns arbitrary finite point sets.
