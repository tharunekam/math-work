# A blocked radius-58 front and an upper-superlevel projection restriction

Let A be the entire 214-element original signed radius-53 sphere in G(2048). Join base matrices when they differ by a single one of the four original marks on either the left or the right. Denote distance to A in this undirected graph by d_bil. For every g in G(4096) of original signed word height h>=59,

    d_bil(reduction(g), A) >= h-55.

In particular all 54,208 lifts of the 6,776 base matrices within bilateral distance three of A have height at most 58. All 115,680 lifts of the 14,460 base matrices within distance four have height at most 59.

## Why the first high step cannot continue

The full 1,712-point inverse image of A has maximum height 57. The complete 6,032 physically marked neighbors determined at edaaf9b666a0d27689dcc00ed85c018f76618034 have height at most 58. The ones reaching 58 are exactly the 36 matrices +/-T^(+/-k) for k={64,510,518,818,1042,1260,1294,1952,1958}. Each of those 36 is a strict local maximum for **all eight** original right and left marks.

For the translations T^(k-1),T^(k+1), the attached eighteen actual determinant-one integral representatives have signed length 57. The unit distance from T^k at 58 proves the matching lower bound. Both signs have equal distance: these witnesses are nonpure and changing one rotation sign exchanges the central signs. Inversion/reflection gives the negative exponents. Left and right translations agree on this cyclic subgroup.

At each of the 36 matrices z, the least length of a pure translation spelling is at least 64 (or there is none). Every shortest signed spelling therefore contains a rotation. Choose its last rotation. The subsequent pure translation block commutes with z; move that suffix to the beginning to obtain a shortest spelling of z ending in that rotation. Deletion gives one rotation neighbor at 57. The two possible rotation neighbors differ by a central sign and have nonzero lower-left residue modulo 4096, so any spelling of either contains a rotation whose sign switches the endpoint. Both neighbors have distance 57. Inversion gives the left counterparts.

Now take any physical two-step bilateral path beginning in the inverse image of A. If its first step ends at height 58, its next step ends at 57 by the preceding obstruction. If the first height is smaller, even parity forces at most 56, again giving final height <=57. For a path of length r>=2 the final height is consequently at most 57+(r-2). Every shortest base path in the bilateral graph lifts through the specified endpoint g, since on each fixed side multiplication by the indicated group element is invertible. Thus h>=59 forces r>=2 and r>=h-55. Finite marked multiplication at base level produces exact cumulative ball sizes 214,968,2844,6776,14460,28924,55516 for radii 0 through 6. For example at distance exactly two all 1,876 new base vertices have original signed base height 51. The estimate is conditional on original height and does not presume a diameter above 58.

Run `node geometry/verify-4096-blocked-58-front.mjs` to check all sign/exponent classes, all eighteen shorter integral witnesses and each base ball. The earlier level-4096 exhaustive star checker supplies the complementary lower bounds and the full first-neighbor list.
