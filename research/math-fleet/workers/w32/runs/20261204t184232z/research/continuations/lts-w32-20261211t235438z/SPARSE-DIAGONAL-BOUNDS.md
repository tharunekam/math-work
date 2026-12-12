# Sparse complementary-diagonal mask bounds

The complementary-diagonal family in AP-DIAGONAL-MASKS.md satisfies a further actual-palette obstruction, independent of APs or any row freeness. All moduli are distinct odd primes. Write g for the number of rows and n for both mask cardinalities, not necessarily full or product masks.

For an actual mixed pair the rotated displacement coordinates U,V are independently signed sums of the CRT weights, although their signs may be correlated by the masks. The entire ambient set S of signed sums has exactly 2^g elements, nonzero and closed under negation, by reduction mod each prime. Its square set T has exactly 2^(g-1) elements. An ordered pair (U²,V²) determines at most four ordered pairs (U,V); each determines the mixed displacement X=(U+V)/2,Y=(U-V)/2. Reduction mod the local prime recovers its local signed unit displacement (the residues -1,0,1 are distinct), and each signed unit displacement determines the unique ordered mixed pair of complementary diagonal digits. Thus at most four actual ordered mixed edges yield a given ordered square pair. For a fixed actual distance label D, each U² in T determines V²=2D-U², so its actual edge fiber has size at most 4|T|=2^(g+1). Summation over the actual complete palette gives

    K >= ceil(n² / 2^(g+1)).

Writing delta=n/2^g, this is K >= delta*n/2. Even with all anchors erased and all target-prime signatures empty, root-scale compression within this family requires delta*sqrt(log n) -> 0. This necessary condition holds for arbitrary correlated masks, unlike the full product sumset proof.

There is also an orientation-imbalance obstruction. Choose a subset I of h rows such that all remaining rows have the same complementary diagonal orientation (A uses equal coordinates and B unequal coordinates, or the reverse). Fix the I-bit word separately in each color, choosing largest fibers of sizes a,b. On the remaining rows, one rotated coordinate depends only on the A word and the other only on the B word. The fixed-row contributions are constants. The resulting affine signed sums have cardinalities a,b, since CRT reduction recovers their varying bits. Squaring gives sets of sizes at least ceil(a/2),ceil(b/2). Their entire sumset is attained on the selected complete mixed subrectangle. The real sumset cardinality inequality therefore gives

    K >= ceil(a/2)+ceil(b/2)-1 >= n/2^h-1.

For h=0 arbitrary sparse masks already satisfy K >= 2 ceil(n/2)-1. If h stays bounded or grows too slowly, the construction cannot solve the root. Neither necessary condition establishes that masks escaping both can compress their actual distances.

The script sparse-diagonal-replay.js reconstructs rotated coordinates directly from the word indices (not from Cartesian coordinate arrays), checks every AP mixed edge, reproduces all eight complete palettes, and independently verifies both fiber capacities and lower bounds. It uses the saved ap-diagonal-results.json as the input. The source and raw output are committed. Same-worker proof review and independent arithmetic, not external peer review.
