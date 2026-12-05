# Rational-function coordinates

Let $A$ be a finite set of points in the Euclidean plane and $R$ the number of its positive distances appearing in at most $|A|$ unordered pairs. If every coordinate is a rational function of one common algebraically independent family of real parameters over the rationals, then $|A|\le 2^R$. Different points and coordinates may use different denominators. There is no bound on polynomial degree or on the number of parameters.

Clear all scalar and polynomial denominators at once. The resulting sites have polynomial coordinates over the integers, with a common real scale. A squared-distance equality in the given configuration then holds as a polynomial identity because evaluation at the given parameters is injective. For every distinct pair its squared displacement polynomial is nonzero. Their finite product is nonzero, so some common integer specialization makes all of them nonzero. This produces integer sites at which every equality of original lengths still holds. Other distances may become equal after specialization.

The Gaussian-integer argument assigns a dyadic order to each realized original distance using its specialized squared norm. Each occupied order contributes a rare distance in the original plane, by the planar bichromatic-diameter bound. The same orders give a binary encoding that separates every pair, proving the inequality. Only the equality-preserving specialization is needed.

The final theorems are `Erdos132.PolynomialSpecialization.rare_of_rational_function_coordinates` and `Erdos132.PolynomialSpecialization.rare_of_fraction_membership`. All 18 research modules compiled and passed the axiom audit under Lean 4.33.1. The complete per-module transcripts are in `../receipts/rational-function-plane.json`.
