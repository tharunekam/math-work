# A four-point obstruction for the first remaining unary word

W05 checkpoint 40 retained four assignments for the word `0110100110110`, with marked sites `[0,1,2,3,4]` and mask 19. This calculation excludes the assignment `[8,1,3,7,5]` under the inherited assumptions for 18 sites, 13 diameter endpoints and components of sizes 2, 5 and 6.

Let (c) be the cosine of the unary angle. Its positive half-angle tangent is less than (1/4), so (15/17<c<1). W05's 26 known within-component squared distances belong to five groups. Their ranks in this case are 8, 1, 3, 7 and 5. Write (z) for the unknown squared distance of rank 4. It lies strictly between the known squared distances of ranks 3 and 5.

The squared distances for each of four selected quadruples use only these six ranks. For each allowable choice of the six pair ranks, coplanarity forces the three-vector Gram determinant to vanish. Factor this determinant over the rationals. A factor with coefficients of only one sign after parametrizing the open (c,z) region cannot vanish. At quadruple `(0,3,7,9)`, three possible factors remain.

For each of these three factors, eliminate (z) against every admissible factor of the next quadruple with a resultant. The union of the possible real roots for one quadruple bounds the possible cosines, and successive quadruples impose intersections. The verifier uses square-free factors, polynomial least common multiples, greatest common divisors and exact Sturm root counts. For the first two initial factors the cosine candidate degrees decrease from 74 and 62 respectively to zero. For the third they decrease from 47 to 11 to zero. Every final greatest common divisor is 1.

The two predecessor files are checked against their Git blob hashes. From the repository root, run the verifier with Python and SymPy.

```sh
python research/math-fleet/workers/w9061612/cp43/rank-four/verify_rank_four.py
```

The receipt records the four quadruples, the three initial factors and the degree following each restriction. Three other assignments for this word still require proof in this calculation.
