# Exact equality on both extremal-capacity hulls of original Vega16 support 22526

Use the graph, the normalized primitive generators, and the two five-dimensional convex hulls C of [Sharp-generator-hulls.md](Sharp-generator-hulls.md), source 5d0529081ab9045d0afb0752b439e18b57b8ca38.

**For every weighting in either C, the minimum unordered energy among halves equals 1/50 exactly when the induced subgraph on its positive-weight vertices is a complete blow-up of the five-cycle. Each of the five classes then has mass 1/5. All other weightings in C have a half of strictly smaller energy.**

Write a weighting as a convex combination of the sharp generators and keep precisely the coefficients that are positive. The support of the weighting is the union of the supports of these generators, independently of the chosen positive coefficients. Nonnegative coefficients prevent any cancellation of a physical vertex. The checker exhausts all 1,023 nonempty subsets of the ten flag-2 generators and all 63 nonempty subsets of the six flag-34 generators.

In a complete five-cycle blow-up, vertices in the same class have identical neighborhoods on the positive support. The checker partitions the union by these neighborhood masks. It requires five independent classes, two complete neighbor classes for each one, and no other neighbors. The resulting simple two-regular quotient on five sites is the five-cycle. It checks directly that every generator involved puts one fifth in each of those classes. This also holds for the actual weighting.

The five class-occupancies of any half are between zero and one fifth, and sum to one half. Their edge products on the five-cycle give the original unordered energy exactly. With two free occupancies, varying them with constant sum gives a concave quadratic (linear for nonneighbors). Choosing a no-larger endpoint at each step leaves two full one-fifth classes and one one-tenth class. Adjacent full classes already give 1/25. If the full classes are nonadjacent, the one-tenth class is adjacent to at least one of them, giving at least 1/50. Choosing classes 0 and 2 full and class 3 half attains 1/50. These class half-occupancies lift to arbitrary physical within-class distributions by proportional allocation.

For every other generator subset, the checker exhibits a physical half table on the *whole* extremal-capacity hull whose mixed check is strictly favorable on a pair of included generators. All its other controls satisfy the weak inequality. At positive barycentric weights the strict pair gives a positive contribution to the slack of the original quadratic energy, even on arbitrarily small relative interiors. The table uses actual boxed half vectors at every original generator. The argument counts strata of barycentric representations and gives the same support-based conclusion on coincident physical points.

| Flag | Positive presentations with balanced support | Presentations with a strictly sparse half | Global tables | Exact integer controls |
| --- | ---: | ---: | ---: | ---: |
| 2 | 30 | 993 | 32 | 1,760 |
| 34 | 19 | 44 | 7 | 147 |

Run `node verify-sharp-hull-equality.mjs` alongside the registered source packets to reproduce `sharp-hull-equality-replay.json`. The table therein groups the presentations by how many sharp generators have positive coefficient.
