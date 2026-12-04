# The sampled ideal relations have index one, not just odd index

The 571-row outside-S valuation matrix of the 589 explicitly given principal elements has two identical rows, belonging to the chosen ideals above 4679 and 4877. Delete one duplicate. The result is a 570 by 589 integer matrix A. In this quotient coordinate system the whole ambient group is Z^570.

The certificate coprime_minors.json designates two sets of nineteen columns to omit. Independent exact PARI determinants of the complementary 570 by 570 matrices have absolute values

    1502262428172197478302795692045201435428046989783099
    265664230808036475336450102681316403898105496667082902.

Their greatest common divisor is 1. For any square submatrix B made from these columns, B adj(B)=det(B) I, so every det(B) times a standard basis vector belongs to the column lattice. Using a Bezout combination of these two determinants shows that **every** integral vector belongs to the column lattice. No inference from approximate real rank or a sampled residue map is involved. Restore the duplicate row: the integer span of the principal divisors is exactly the hyperplane equating the duplicated coordinates, with index one.

Consequently 569 individual prime ideals in this list are principal modulo primes above S (their ordinary S-ideal class is trivial). The product of the other two is also principal modulo S. Neither of those two ideals is shown individually principal by this matrix. No assertion is made that the 571 ideals generate the full S-class group. The arithmetic proof requires the *complete* outside-S divisors, not just truncated valuations; those were independently checked in the projected-units packet.

verify_index.py rebuilds the matrix from the replayed integer data and computes both large minors directly. The separate free-coordinate computation in divisor_index.py agrees: the pivot determinant and the index of the allowed free-coordinate lattice both equal the first displayed integer. Neither the lattice reduction that found the minors nor this secondary reconstruction is necessary to verify the two-minor proof.

The earlier parity statement that 569 of the individual ideals have odd order modulo S is therefore strengthened to order one. This establishes the class of each specified ideal, not an oddness or triviality theorem for the class group as a whole.
