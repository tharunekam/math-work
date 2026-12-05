# Divisibility of the second exponent at level 23

Let n be unitary perfect. Assume v₂(v₅₃(n)) = 23 and every repeated odd prime dividing n belongs to {53,r}. The two disjoint successor paths already force r = 970157363036161, r² ∣ n, and an even exponent f = vᵣ(n). The thirteen certificates here exclude v₂(f) = 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16. In particular 128 divides f.

Each row starts with a prime q dividing r^(2ʲ) + 1. If v₂(f) = j, then q divides rᶠ + 1 and hence 2n. All vertices in its successor paths are odd primes distinct from 53 and r. Each present vertex p therefore occurs simply and supplies p + 1 to the unitary sum. The paths end at either one supplier of a square or two distinct suppliers of the same odd prime.

The j = 1 certificate uses 76753971639749. Modular exponentiation verifies that this prime divides r² + 1, and 25 divides 76753971639750. Thus this case follows directly without a condition on the binary component of n. For j = 2 the prime 2722791313129 supplies 17, which in turn supplies 3². These provide a short formal route to the numerical obstruction previously recorded in the two-repeated-prime certificate. [Earlier native certificate](https://github.com/tharunekam/math-work/commit/07f1cd651f8127ed636fc1306255fe09e4139262)

Run `python verify_secondary_paths.py` next to the source and JSON. It checks the recursive prime proofs, each instance in the Lean source, and the final implication on residues modulo 128. The pinned research suite compiles the Lean proofs and audits the dependencies of each named theorem. This checkpoint records the exact source pending its kernel run. The first remaining exponent level is 7.
