# A same-digit diameter forces four true lengths in one bank on the full residue plane

Let S be any finite planar Euclidean configuration normalized at a conjugation-stable place over five with residue F25 and physical conjugation inducing Frobenius. Suppose all 25 residue digits are occupied and at least one diameter segment has both endpoints in the same digit. **One of the four nonzero residue-norm banks then contains at least four distinct true Euclidean distances.** Other digits may have arbitrary multiplicities. The proof uses neither abundance nor an equilateral-free assumption.

Assume at most three true lengths in each bank. Choose a representative per digit, including one endpoint of the proposed diameter segment. Reserve its mate as a twenty-sixth site. Normalize any two representatives to 0 and 1. The choice of representatives and anchor merely applies a Euclidean similarity to the physical problem.

## Full representative charts

The reduction of SEVENTEEN-DIGIT-LIFTS.md gives either the first nonzero tangent chart at a real grade strictly before v(5), or the ring chart modulo 25. The nonzero affine tangent case is excluded already on nineteen occupied digits by NINETEEN-AFFINE-PHASES.md. The allowed nonaffine tangent and ring charts were searched over all padded (3,3,3,3) portfolios, with one representative per residue digit. A true squared length always has one chart code.

For a bank with three observed codes, all three are singletons in the sense that equality of any such code forces equality of the actual length. With two observed codes and at most three true hues, at least one of its codes is a singleton, and the verifier tries each as a possible guaranteed singleton. With only one observed code it places no singleton constraint. These alternatives exhaust every possible physical splitting of the observed code slots.

To eliminate equivalent full-support charts, reanchor at every ordered pair of distinct representatives and optionally conjugate the coordinates. In the ring case this sends z to (z−z_s)/(z_t−z_s) in (Z/25Z)[j], with j²=−2. Its denominator is a unit because the anchor digits differ. In the nonzero tangent case write the residue coordinate and leading correction as d and w(d). The new digit is d′=(d−s)/(t−s) and its correction is

w′(d′)=(w(d)−w(s)−d′(w(t)−w(s)))/(t−s).

This follows by expanding the normalized complex quotient to first order. Conjugation and multiplication of all corrections by one nonzero element of F5 are also allowed: the latter changes the choice of real tangent divisor. These operations preserve the property of admitting a physical realization with a three-hue cap in every bank and permute true code partitions.

## Integer affine relations and the physical metric

If AB and CD have the same singleton code, and AC and BD have another common singleton code, opposite sides of the quadrilateral are equal. When the residue diagonals A−D and B−C are independent in F5², the physical diagonals cannot be parallel. Subtracting squared distances then forces A+D=B+C, as in THREE-EXTRA-ALL.md. Every such relation provides an integer row (+1,+1,−1,−1) annihilating each of the two physical coordinate columns, as well as the constant column.

Rank at least 23 modulo 101 would force 25 points to be collinear, since the real kernel has dimension at most two. An endpoint on a line sees 24 distinct positive lengths, contradicting the overall cap of twelve. If the rank is 22, any noncollinear physical realization forces the integer affine system to have rank exactly 22 over the rationals. Select independent rows and solve their three-dimensional kernel. The three free-coordinate solution vectors sum to the constant vector. Use the first two as positions p_i in a rational plane; the true physical positions are obtained by an affine transformation of these p_i. Their squared distances are therefore specified by an unknown positive-definite Gram matrix with three coefficients A,B,C.

For every singleton code, all differences (x,y) giving that code must have the same value of Ax²+2Bxy+Cy². Subtraction gives homogeneous linear rows in A,B,C. If the resulting rank is three mod 101, the exact rational equations force zero Gram. The coefficient lifting here is valid because the selected 22 affine pivots are nonzero mod 101: solving them over the rationals has denominators not divisible by 101, with the computed modular nullspace as their reduction.

There are 2,360 nonaffine tangent visits and exactly five tangent similarity orbits. Four orbits force collinearity and the remaining one forces zero Gram. Thus a physical full support with three hues per bank cannot realize a nonzero tangent before the ring grade.

The ring calculation has 79,500 padded clique visits, representing 26,700 distinct normalized full ring charts. Their reanchoring and conjugation orbits number thirty. The singleton alternatives give sixty profiles: thirty-seven force zero Gram, while twenty-three give a one-dimensional rational Gram solution up to an overall scale.

## Exact trilateration of a candidate diameter mate

For each remaining ring profile the verifier solves the affine rows exactly with integer fraction-free elimination and back substitution. A common denominator gives integral positions in the abstract plane. It checks every affine relation on these positions, takes the cross product of two independent Gram rows to get a primitive integer Gram vector, and checks all metric rows exactly. Each of the twenty-three profiles has a positive-definite Gram and no bank exceeding three actual representative lengths.

At least eleven true representative lengths occur, by TWENTY-FIVE-ELEVEN-LENGTHS.md. Hence at least three banks already have exactly three true hues. For each proposed marked digit m, pick three noncollinear representatives p,q,r whose distances to a site in digit m must belong to those saturated banks. The verifier checks noncollinearity exactly. There are at most 3³ assignments of squared distances from such a site to p,q,r. Taking differences of those squared-distance equations gives a nonsingular two-by-two rational linear system for its coordinates. Substitution in the first exact quadratic equation removes false intersections. This accounts for every real position of a possible mate, without assuming its coordinates rational beforehand.

Discard duplicate or already occupied positions and test every cross bank against its three-hue budget using all twenty-four other digits. The test even permits a candidate that would have the wrong residue in a particular true realization; imposing the intended residue can only remove a candidate. The viable cases include 160 possible extra positions counted across profiles and proposed digits. None is a diameter mate. In every case the proposed inner squared length fails to exceed the largest squared cross length already seen. Strict inequality is necessary for a diameter here: the inner squared length has positive valuation and squared cross lengths are units, hence it cannot equal any of them.

This proves the four-hue conclusion. For example, when all other occupied digits are singleton or doubled and there are t=5 or 6 doubled diameter digits, each bank receives at most 75+6t+binom(t,2) total cross pairs, strictly below 4(26+t). Four abundant hues cannot fit in any bank, so some cross length is rare in addition to the diameter.

Run `node full-plane-tangent-metrics.mjs` and `node full-plane-ring-mate.mjs`. The corresponding JSON receipts contain each orbit's representative motion, its observed banks and pin alternatives, and the exact positive spectra and mate counts for every remaining ring profile. These are ordinary arithmetic certifications; the full family theorem is not yet a Lean kernel theorem.
