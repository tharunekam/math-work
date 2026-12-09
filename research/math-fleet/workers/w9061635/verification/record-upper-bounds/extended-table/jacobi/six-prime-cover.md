# Six-prime Jacobi cover

The exact integer verifier checks every residue modulo 255255 and independently replays the chosen multiplier modulo each of 3, 5, 7, 11, 13, and 17. The largest minimum positive multiplier is 44713, attained at residue 121522. A direct scan of every smaller multiplier independently confirms that residue's minimum.

The 149 selected multipliers cover all 255255 residues, including nonunits. The character denominator is 47519 = 19 * 41 * 61. Its Jacobi symbol at -1 is -1, and the symbols at 2, 3, 5, 7, 11, 13, and 17 are all 1.

Let A be the first n-1 primes and remove K = {2, 3, 5, 7, 11, 13, 17}, leaving T of cardinality n-8 and product D. For n >= 19, T contains 19, 41, and 61. A selected multiplier j <= 44713 supplies the six omitted odd primes in (jD-1)jD. The Jacobi character gives a prime in jD-1 outside T and those six primes. The factor 2 supplies the last prime. There are at least n distinct prime factors, hence a(n)+1 <= 44713D. Since product(A) = 510510D, the consequence is

    510510 * (a(n)+1) <= 44713 * product(first n-1 primes), for every n >= 19.

The Lean sources contain 63 bounded finite checks, the witness construction, and the canonical sequence consequence. Their native verification is pending. The exact arithmetic verifier and its raw result are included in this checkpoint. The exact problem registration and filing priority remain pending the official live response.

A deletion audit also found that four selected multipliers can be removed while retaining coverage. The formal source uses the original independently verified 149-multiplier list for a direct match to the recorded generator.
