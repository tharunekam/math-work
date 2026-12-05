# Cost of imposing a second quadratic norm on every Gaussian cross distance

Let A,B be finite subsets of the Gaussian integer plane, each of size n, in independently translated integer index squares of side T. Suppose every squared cross distance has a representation x²+2y² with integer x,y. Then, as T tends to infinity,

    n ≤ T² exp{−(log 2 + o(1)) log T / loglog T}.

No assumption on independence, periodicity, density, digit structure or positions of the two squares is needed. The common Gaussian coordinate system and the condition on every cross distance are essential.

## A sharp local capacity estimate

Take a prime p≡5 mod 8 and R=Z/p²Z. The square root of −1 modulo p lifts to R, so the Gaussian norm is equivalent by an invertible R-linear change of coordinates to the product of two coordinates. On the other hand −2 is a quadratic nonresidue mod p. Consequently p dividing x²+2y² forces both x and y divisible by p. In split Gaussian coordinates every cross pair therefore satisfies the restriction that p dividing (a₁−b₁)(a₂−b₂) forces p² to divide that product. The same property holds for the Cartesian product of the two projected masks in R², since any projected pair has an actual pair of representatives.

For a fixed first-coordinate residue modulo p, call the two fibers A_u and B_u. If B_u uses at most one second-coordinate residue modulo p, then |B_u|≤p². Otherwise choose b,b′ in B_u with distinct second-coordinate residues. Each a∈A_u disagrees with one of these residues. For that pair the second-coordinate difference is a unit and the first-coordinate difference is divisible by p. The local restriction forces a₁ to equal b₁ or b′₁ modulo p². Thus |A_u|≤2p². In either case at most one color has more than 2p² points in this fiber. The argument holds with the two coordinates exchanged.

Let u and v be the fractions of first- and second-coordinate residues in which A has more than 2p² elements. The corresponding fractions for B are at most 1−u and 1−v. In either color at most 4p³ points have a coordinate outside its own two large-fiber sets. For the population fractions α=|A_mod|/p⁴ and β=|B_mod|/p⁴ this gives

    α ≤ uv + 4/p,          β ≤ (1−u)(1−v) + 4/p.
    √(αβ) ≤ min(1, 1/4 + 8/p).

For the last inequality put e=4/p and use uv(1−u)(1−v)≤1/16 and uv+(1−u)(1−v)≤1. The leading constant is sharp. Take one coordinate residue set of size (p−1)/2 and the complementary set in the other coordinate, use their Cartesian product for A, and swap the sets for B. Take all lifts to R². The two colors have equal size, their differences are units in both coordinates, and √(αβ)=(1−p⁻²)/4.

## Passage to growing integer masks

For any finite collection P of such primes put Q=∏p². The Chinese remainder theorem injects the joint residue support of each color into the product of its separate supports. Therefore the geometric mean of the two joint population fractions is at most ∏ min(1,1/4+8/p). This uses only projections and includes arbitrarily correlated masks. If Q≤T, each joint residue occurs at most ⌈T/Q⌉²≤4(T/Q)² times in either index square. The factor four is paid only once, so n ≤ 4T² ∏ min(1,1/4+8/p).

Order the primes 5 mod 8 as p_j and take the longest initial segment with Q≤T. The prime number theorem in this fixed progression gives p_j∼4j log j. Hence log Q∼2r log r, where r=|P|, and the next prime changes log Q by o(log T). It follows that r∼log T/(2loglog T). The logarithm of the product of the local capacity bounds is −r log 4+o(r). This proves the stated estimate.

More generally the argument uses only the existence of a set of split Gaussian primes p_j=j^(1+o(1)) for which every cross squared norm avoids valuation one. This includes a fixed second imaginary quadratic norm form with a positive-density set of rational primes that split in Q(i) and are inert in the second field, after discarding primes dividing its fixed coefficients or normalization.

## Consequence for a proposed counting construction

Take T to be the largest coordinate span of either color plus one. Its largest cross squared length X is at least (T−1)²/4, by applying the triangle inequality to two extreme same-color points and any opposite pin. Every prime 1 mod 8 is represented both as a Gaussian norm and as x²+2y². This follows from splitting and the Euclidean rings Z[i] and Z[√−2]. The number of simultaneously representable integers up to X is thus at least c T²/log T. Compared with the population bound it is larger than n by a factor tending to infinity. Counting the entire permissible norm set up to the actual maximum cannot prove a balanced improvement in this construction. A small set of actually occurring values within that envelope is a separate possibility.

The local constants, the correlated CRT step and the asymptotic exponent were independently checked. This is an ordinary mathematical argument for the full second-norm restriction.
