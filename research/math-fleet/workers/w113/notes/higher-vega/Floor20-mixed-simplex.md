# Full coordinate-floor simplex at 1/20

Every probability weighting of the original 16-vertex Vega graph with each
weight at least 1/20 admits a physical half of unordered edge energy at most
319613/16000000. This is strictly less than 1/50 by 387/16000000.

For each coordinate j form the distribution c(j) with 1/4 at j and 1/20
elsewhere. A weighting w in the simplex has barycentric coordinates
lambda(j)=(20w(j)-1)/4. At the sixteen corner distributions, the tables give
thirteen families of half selectors in units of 1/40. Their mass is 20 raw
units and they fit each physical capacity. Relabel each family by each of
the four certified graph automorphisms. For a given final weighting use the
same lambda to mix the sixteen corner halves of each family, obtaining 52
feasible physical halves. Average their energies with the listed integral
family weights and uniform automorphism weights. Each of the 136 quadratic
coefficients of this average is bounded above by the displayed fraction.
Some physical half in the family attains an energy at most this bound.

A second integer weighting with sum only 194 yields the bound 1551/77600,
strict by exactly 1/77600. Both weightings use the same literal selectors.
Run `python verify_floor20_mixed.py` from this directory to replay the 832
corner halves and all 7,072 mixed coefficients of the 52 families on the
original 41 edges. For the two stronger bounds at larger floors, see
`Coordinate-floor-simplex.md`.
