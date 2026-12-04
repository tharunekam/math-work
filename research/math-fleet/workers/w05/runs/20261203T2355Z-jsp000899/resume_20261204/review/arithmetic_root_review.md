# Root review of arithmetic obstructions

These reviews concern exact ordinary mathematics, not original-target Lean verification.

## Rotation-ring gcd

Input `../concurrent_review/rational_rotation_separator.md`, SHA256 `290fc752ac9648f54fe2e9f0cfaf4aca6c725c5052205982d6bed83d4fee0208`.

The identity n(u−1)²+mu=0 for an isosceles squared ratio m/n proves that every numerator is in the augmentation ideal, since u is a unit. Conversely a common prime divisor of the reduced numerators divides none of their denominators. Every rotation and its inverse are integral at every extension of that prime, and their common reduced quadratic is(X−1)². Reduction therefore gives a unital map annihilating the ideal. The finitely many rotations generate a number field because each satisfies a quadratic polynomial over Q. The localization/Nakayama construction gives distinct site labels on every subset; equal spokes have equal labels. Thus the inherited distance separation required by the cited pin-count induction is valid. The supplied gcd1 triangle is an obstruction to this criterion, not to the desired distance inequality.

Verdict: passed.

## Large ramified prime

Input `../concurrent_review/large_ramified_prime.md`, SHA256 `b89fa2c0daf2378abf3dd0f0463fc277f3a97fbde13536fb4875d8a9ece3c389`.

In the finite midpoint lemma the reduced matrix is nonsingular modulo2 because its endpoint edges form a spanning tree. Its determinant is therefore a nonzero odd integer. The actual distinct labels give a nonzero kernel vector over the residue field, hence its characteristic divides the determinant. Expanding each row into two directed incidence rows yields at most2^(s−1) determinants, each0 or±1. Oddness sharpens this to2^(s−1)−1. The argument works over any field of the specified odd characteristic, not only its prime subfield.

At a conjugation-invariant place with trivial residue conjugation, normalizing a minimum-valuation difference makes the occupied residue set nonconstant. Equal spokes reduce to equal targets or a midpoint edge. A component cut of the disconnected midpoint graph therefore separates the pinned palettes. This construction repeats on every subset. For rational squared ratios, normalization and polarization put all coordinates in one imaginary quadratic field; the intrinsic Gram determinant squareclass is correctly identified. Odd primes dividing its squarefree discriminant are ramified and supply the required place.

Verdict: passed. Small ramified primes and inert/split cases without this additional prime remain.

## Parity rank and lattice discriminant

Input `../concurrent_review/parity_lattice_discriminant.md`, SHA256 `b53aeb00d786bc311af1088eedc09bd2a2954926a49902e8f1a8f13fb5f01535`.

A nonconstant binary kernel label makes every length class either wholly cross-cut or wholly within-cut. Applying the earlier majority-subset count with the proper larger part contradicts minimality. Hence the equal-length comparison rows have rank n−1; deleting one column preserves it because each row sums to zero. Every signed incidence comparison matrix reduces to this same nonsingular matrix modulo2, giving a nonzero odd determinant. Its multilinear incidence expansion proves the stated absolute bound for all sign choices.

After scaling rational squared lengths to relatively prime integers, the finitely generated lattice of all site differences has integral norms by polarization. Any common divisor of its quadratic-form coefficients would divide every normalized site distance, so the form is primitive. Even middle coefficient gives a nonconstant norm parity on this lattice, which the previous rank condition forbids.

For an odd discriminant prime, one pure-square coefficient is a unit. In4aQ=L²+HY² each equal-norm comparison makes one signed difference of L-values divisible by p^ceil(v_p(H)/2). The signs may be chosen independently for each prime. A projected site value is a unit because the site differences generate the full lattice. The adjugate then makes the signed determinant divisible by that prime power. Taking all sign determinants accounts for the prime-dependent choices, giving the claimed divisibility into the square of their product. Walsh orthogonality and the arithmetic-geometric mean give the optional product estimate.

Verdict: passed. This is a necessary condition on a minimum counterexample with rational squared ratios, not a bound excluding all discriminants or all real configurations.
