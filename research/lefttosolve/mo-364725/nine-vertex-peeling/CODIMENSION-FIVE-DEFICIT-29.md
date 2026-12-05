# Codimension five, deficit 29

For any genuine original X with codimension five and required top-facet count at most 29, there is a same-ground integral-acyclic completion. More generally a physical four-boundary matrix of binary and rational rank at most 29 has a basis of its integer column image among its actual columns whenever that image is primitive. The following argument even constructs a unit minor under the primitivity hypothesis.

Choose a binary column basis, which is also a rational basis of the same size. For at most 28 columns apply 5ed264ae60b0e0048432bea0f5515baea8a09221. The exhaustive minimum-link run at cap 29 uses 497 exact input links on 7 through 18 vertices, analytically welds 38, and completes 40,147,093 search states with 263,622 dependent extensions discarded and zero cutoffs. It finds the known 28-member carrier and two 29-member closed presentations, all on eight vertices. There need be no assertion that the two presentations are inequivalent.

The existence of the smaller closed type does not omit a hidden 29-member core. If a nonempty proper closed subfamily occurs, it must already be the 28-member cyclic carrier. To keep closure after adding just one new member, all of its four-subfaces must already be occupied. Each of the seven such physical columns belongs to the same rational span with denominator three. Reduction modulo two is legitimate and gives binary dependence, contrary to the basis hypothesis. In the minimum-link weld step a hypothetical closed 29-set family would reduce to size 25, which is impossible. All other closed families without a proper closed subfamily are captured before the first search closure, just as in the cap-28 proof.

If the 29-column family peels entirely, it already has a unit minor. If it is closed, the two exceptional 29-presentations are tested directly. In the other case either a triangular family remains after one peel or exactly the 28-member cyclic carrier F remains after removing one five-set t. Let E be the tetrahedral rows of t outside the occupied rows of F. This set is nonempty. If |E|≥2, every different physical column in the same rational span must be supported on F's rows: a nonzero t coefficient would require every element of E, but two different physical five-sets share at most one four-ridge. Primitivity then forces a new supported column outside the index-three lattice of F; its known one-column exchange gives a unit, with any row of E as the final separate pivot. If |E|=1, t uses only the carrier's eight vertices, since a new vertex occurs in four exterior rows. There are 14 possible such t. Any other physical column in the enlarged span likewise uses only these eight vertices.

For both closed presentations and each of these 14 one-exterior-row cases, five_set_exchanges_29.py computes one exact nonsingular 29-row square with determinant ±3, its rational inverse, and tests all actual five-sets on eight vertices. It verifies the coordinate equality on *every* physical row before classifying lattice membership. All 130 out-of-lattice column occurrences admit a one-column replacement determinant ±1 on the same selected rows. The complete physical image is primitive and the initial index-three lattice is not, so at least one of these columns must be available. This proves the claimed physical unit. For the original use the integral four-boundary of X's combinatorial dual; its primitive image has rank exactly the deficit, as established at 5ed264ae.

Reproduce the complete output with

```sh
node minimum_five_set_links.cjs 29 > five-set-carriers-29.links
g++ -std=c++20 -O3 -Wall -Wextra -Werror five_set_carriers.cpp -o five_set_carriers
./five_set_carriers 29 30000000 < five-set-carriers-29.links > five-set-carriers-29.log
python3 five_set_exchanges_29.py
```

The compressed immutable input, complete stdout and detailed exchange records are in five-set-carriers-29-receipts.json at addbf33d5c90881c284f935514344f58f4af8512. SHA-256 values in that order are 68b6a71f49d6ec464c92ba57d5b8b6435d560f1e328942eac7616f4a8bbc4b3b, 0ffa2d4ca0e2e57b3245daec7e0f58ffc0535e48e58a6e5c61f743b48019c0e8, and 2b5daab826cf003348824521bc9ce152f88cbdcb41daad7e9091e5195ad4aadb. Both native commands exited zero. The unrestricted original is still open.
