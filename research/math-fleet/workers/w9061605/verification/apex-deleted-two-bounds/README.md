# Strict sparse-half bounds for the apex-deleted Vega graph

On the induced Vega graph with labels 0 through 13, take arbitrary nonnegative real vertex weights of total one. Suppose vertices 0 through 7 have combined weight at least one half. When every independent set has weight at most 9/25, a dominated half of ordered edge energy at most 27/800 exists. The bound is strictly less than 1/25 throughout the larger region where all independent sets weigh at most 3/8.

A half has total mass one half and respects each vertex capacity. The ordered energy counts each undirected edge twice. The graph automorphisms allow vertex 8 to have largest weight in the orbit {8,9,11,12}. Complementary closed halfspaces cover this oriented domain. At each terminal region, the linear certificates prove that taking the indicated subset in full and adding its half-mass deficit from the designated pivot respects every capacity.

The verifier subtracts the convex combination of candidate energies and a sum of nonnegative products of the hypothesis forms from the squared total divided by 25. All residual monomial coefficients are positive on each checked certificate. The smallest residual coefficient divided by the corresponding coefficient in the squared total supplies a uniform saving for every real weighting. At least one candidate has energy at most the mixture average.

Run `python3 replay.py output` with NumPy, SciPy and SymPy installed. Both the full certificate trees and the exact rational margins are written to the output directory. The verifier uses Python's standard library. The search is adapted from the [heavy-star worker's sparse-cut method](https://github.com/tharunekam/math-work/commit/cab699ae1168696a0bef6ff3be234429737df6b2).
