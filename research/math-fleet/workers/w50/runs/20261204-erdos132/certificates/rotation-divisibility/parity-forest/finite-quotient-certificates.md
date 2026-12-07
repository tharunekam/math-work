# Finite quotients as certificates for logarithmically many rare distances

Write B=2^(n−1)−1. The rooted-forest determinant theorem shows that a configuration with n>2^R produces an odd sum of ≤B realized rotations and their products equaling zero. Therefore any ring specialization in which the image group admits no odd zero sum of that length proves n≤2^R. This test requires neither a complex lifting of the specialized model nor connectedness of the parameter space.

## Sharp four-direction test over a Gaussian quotient

Suppose the rotation ring admits a specialization to Z[i]/(a+bi) sending all realized rotations into {±1,±i} modulo the ideal, where a+bi is nonzero. If a+b is even, or if |a|+|b|>B, then n≤2^R. This works for composite ideal norms and for arbitrary configurations of sites in the real plane.

The shortest odd length of a zero sum of the four permitted residues is exactly |a|+|b| when a+b is odd, and no such odd sum exists when a+b is even. To prove this, lift a putative odd sum of N unit steps to X+iY∈(a+bi). Its coefficient parity X+Y agrees with N, so it is a nonzero Gaussian multiple. A unit multiple has Manhattan length |a|+|b|. A nonunit multiple has Euclidean length at least √2 |a+bi|, already at least |a|+|b|. As N≥|X|+|Y|, the claimed lower bound follows. Conversely the modulus itself is a sum of exactly |a|+|b| allowed steps. When a+b is even, every ideal member has even coefficient sum. The result is exact for the four-step alphabet; a proper subgroup image can have a longer shortest odd relation.

For a prime p≡1 mod 4 and a fourth-root subgroup in F_p, write p=a²+b². Its exact shortest odd length is |a|+|b|. For p≡3 mod 4, a fourth-root subgroup in F_(p²) has shortest odd length p because (p) remains prime. For rotations specializing to ±1 alone in odd characteristic p, the shortest odd length is p. More generally for ±1 in Z/kZ the threshold is k when k is odd and it is infinite when k is even.

For any fourth-root substitution of abstract angular generators that need not extend to a complex character of the original group ring, evaluate the integral Laurent relation ideal in Z[i]. The resulting ideal is principal. If it is zero or its Gaussian generator fails the parity or size test, the planar set has n≤2^R. Reducing modulo this ideal makes the required specialization well-defined.

## Higher roots in finite fields

Let k be finite of characteristic p and let d be the order of the image of the rotation group. Let f be the degree of F_p(ξ) for an element ξ of order d (take f=1 for d=1). Define ℓ to be the least odd prime divisor of d or infinity if there is none. If ℓ>B and p^f>B^φ(d), then n≤2^R. Indeed lift each term of a putative odd zero sum to the same power of a primitive complex d-th root ζ. The lift cannot vanish in characteristic zero by the theorem of Lam and Leung. Its algebraic norm is a nonzero integer of absolute value ≤N^φ(d). Its principal ideal is contained in the kernel prime of Z[ζ]→F_p(ξ), so p^f divides that norm. This contradicts the strict bound. The minimum of ℓ and p^(f/φ(d)) is consequently a valid lower bound on finite-field odd zero-sum length. The four-direction formula above is more precise in the split prime case.

At d=2^e (e≥1) the signed roots in the standard cyclotomic integral power basis are exactly the signed coordinate vectors. For any integral ideal, the shortest odd length therefore equals the least coefficient ℓ¹ norm over its elements having odd coefficient sum, with infinity when the set is empty. This describes the general finite-quotient test as an exact lattice minimum.

The replay is a breadth-first traversal in each finite Gaussian quotient with an extra bit recording the parity of the walk. All 1,084 moduli a+bi with |a|,|b|≤16 and norm at least two were tested, counting associates separately. It visited 295,928 states; 544 moduli admitted no odd closed walk and all 540 others attained the claimed exact length. The Lean kernel source develops the integer-coordinate lower bound and the even-modulus obstruction; the finite-field and cyclotomic norm consequences are conventional deductions.
