# A saturated seed cannot start a counterexample

The eight-point Harborth configuration has exactly two seed points on the perpendicular bisector of each of its 28 pairs. The exact integer-ring calculation in `saturated_bisectors.py` checks this statement and all 56 nonzero triple determinants. Coordinates use pairs of integers to represent a+b√3, with a common factor 2 applied to the usual model.

Consequently, if a larger no-three-collinear planar set contains a similar copy of H8, every additional point q has eight different distances to H8. Otherwise q would lie on the perpendicular bisector of two seed points. That bisector already contains two distinct seed points, creating three collinear points. Therefore every such superset with 9 through 17 points satisfies the global half-bound. This is a restricted deduction, with no priority claim, not a solution of Erdős 1082(i).

The argument generalizes: if every pair bisector of an m-site seed contains two seed sites, any extra admissible point sees m distinct distances to the seed. The discovery screen `extensions.py` used floating point to enumerate bisector intersections and circle intersections. Its absence of candidates is not a certificate; the separate exact saturation calculation supersedes it for this seed.

Reproduce with Python 3.12: `python3 saturated_bisectors.py`. The receipt includes the executed source hash. No Lean verification is claimed.
