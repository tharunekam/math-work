# A sparse half on every Vega16 image at minimum degree 83/250

Every finite simple graph H on n vertices admitting a homomorphism into the sixteen-site Vega graph has a set of exactly ⌊n/2⌋ vertices spanning at most n²/50 edges whenever its minimum degree is at least **83n/250**. The degree floor is 0.332n, a loss of **n/750 from n/3**. This improves the [previous direct threshold of 333/1000](Direct-degree-333-thousandths.md) by a factor of four in the allowed loss. The theorem allows nonsurjective maps. For positive probability weights, impose the analogous floor on the neighbour mass of every occupied vertex and use a fractional half.

Each of the 108 supports outside the prior unrestricted mapping domains obeys the strict energy bound 99,999/5,000,000 throughout this interval. The 65,420 rigid support masks and the eight further masks covered by Bispo’s theorem account for the rest. The [earlier degree-variation result](An-explicit-degree-loss-on-Vega16.md) gives the equality classification on every support for degree at least 1/3−1/2,000,000.

| Minimum degree | Representatives tested | Nonempty closed polytopes | Generator incidences | Physical orders | Positive squares | Exact mixed comparisons |
|---|---:|---:|---:|---:|---:|---:|
| 133/400 | 39 | 27 | 16,399 | 129 | 72 | 10,588,893 |
| 83/250 | 39 | 33 | 16,658 | 163 | 75 | 10,622,083 |

The intermediate [133/400 certificate](direct-133-400.json) supplies an independent comparison point. At [83/250](direct-83-250.json) six of the previously empty intersections with the independence cap have become nonempty. Their representatives 24543, 30718, 30719, 57311, 61407 and 61439 have 24, 24, 26, 26, 26 and 28 generators respectively. New physical lotteries cover all six.

The integer comparison, convex interpolation, nonnegative square correction, and transfer to the original graph are as in the [direct certificate proof](Direct-degree-333-thousandths.md). For each rule an order of the literal sites fills to half capacity on every extreme ray. Both registered certificates specify all positive tickets, the signs and values of the corrections, and the hash of the complete sorted list of original degree-cap vertices. The nonnegative expectation over the tickets gives a genuine physical half throughout the continuous polytope. The separate independence-range argument covers each cap complement.

Run `python3 replay-lower-degrees.py direct-83-250.json` or `python3 replay-lower-degrees.py direct-133-400.json` from this directory with NumPy and a C++20 compiler. Each replay independently reconstructs the vertices from the actual adjacency inequalities, checks the box and mass constraints, and verifies every corrected mixed comparison by signed integer arithmetic.
