# Record bound from a multiplicative character

Let B={3,5,7,11,13}, M=15015, and Q=37·83=3071. The Jacobi character modulo Q takes value +1 on 2 and every member of B, and sends −1 to −1. For any positive j and any D divisible by Q, jD−1 must have a prime p outside {2}∪B. This p also cannot divide D because it divides jD−1.

Let T be odd primes disjoint from B, let D be their product, and suppose Q divides D. For every residue D modulo M, at least one of the 92 integers in the explicit cover is at most 2974 and satisfies (jD)² ≡ jD modulo M. Therefore the pair jD−1 and jD covers T, B, 2, and the additional prime p, giving |T|+7 distinct primes at an index at most 2974D−1.

Taking T to be the first n−1 primes with {2}∪B removed works at every n≥24, because among the first 23 primes are both 37 and 83. If P is the product of those first n−1 primes, this proves 30030(a(n)+1) ≤ 2974P. Relative to choosing n−2 odd primes and using the two even-neighbor factors, the multiplier is 2974/15015≈0.198. This is a bound for all later levels independently of a numerical witness. For an actual first crossing with D|m(m+1), the entire remaining cofactor m(m+1)/D is at most 2974m.

`select-cover.cjs` independently constructs and validates the complete sparse lists for every residue, including nonunits. Each Lean module checks the concrete multipliers with kernel reduction and proves the Jacobi signs using quadratic reciprocity. `check_jacobi_windows.py` saves the unmodified Lean output and audits axiom reports. Larger covers are exploratory exact arithmetic and are kept out of the five-prime Lean target.
