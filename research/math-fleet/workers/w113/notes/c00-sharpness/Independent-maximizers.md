# Independent sets along the balanced-cycle ray

Number the original five core vertices 0 through 4 and the exterior vertices 5 through 12. Write C = {0,5,6,7,8}. For the capacity w(e) obtained by mixing the uniform distribution on C with weight 1−e and the uniform distribution on all 13 vertices with weight e, the maximum mass of an independent set is 2/5−e/65 for 0≤e≤1.

An independent set I has a = |I∩C| ≤ 2 and b = |I| ≤ 5. Its mass is (1−e)a/5 + eb/13. Every e in the open interval (0,1) gives a positive coefficient to both counts, so equality requires both counts to attain their respective maxima. Exactly three sets satisfy this requirement.

| Flat vertices | Bit mask |
| --- | ---: |
| {0,1,6,10,11} | 3139 |
| {2,3,5,7,12} | 4268 |
| {0,1,7,9,12} | 4739 |

At e=0 there are 45 maximizers. At e=1 there are four, comprising the three displayed and {2,3,8,10,11} (mask 3340).

Lean 4.33.1 checked the numbers and masks over the original graph in C00IndependentFaces.lean by kernel reduction. Both printed axiom lists are empty. The imported C00PrimitiveGuard object was authenticated at 544894d35361248228968fe97e836511d27a23c2. Its previously checked recursion counts all 177 independent subsets and bounds a and b. The exact_counts_and_masks theorem accumulates four counts in radix 256. Each count is at most 177, so no carries occur. The last count checks discrepancies between membership of the displayed family and simultaneous equality.

The two original real-typed source modules at ed2518ee22b93b40ec34421254cceb35d3195403 state admission of the positive ray under the original H1 and C00 predicates. The shared-host local process received signal 9 before producing a Lean diagnostic or an object. Its authenticated input was the original 182,646,816-byte import slice from archive 15926585423. The new positive receipt in this directory covers the discrete maximizers.
