# A strict two-coordinate local optimum in Q7 with positive defect

The seven edge masks are in `verify_q7_pair_duals.py`. Within each
coordinate, bit positions follow increasing integer labels of endpoints
having zero in that coordinate. The graph has 286 edges. Direct
enumeration of the 672 coordinate squares gives the following counts.

| Retained parallel-edge multiplicities, sorted | Squares |
| --- | ---: |
| 0,0 | 2 |
| 0,1 | 98 |
| 1,1 | 98 |
| 1,2 | 474 |

Thus the graph is square-free and D=2. Its degree histogram at degrees
3,4,5,6,7 is respectively 18,50,44,14,2. The sum of (2d−7)² equals
912, independently recovering D=(912−7·128)/8=2.

For each of the 21 unordered pairs of coordinates, **every distinct
square-free completion with the other five coordinates fixed either
loses edges or preserves edge count and increases D**. The certificate
also excludes equal-score changes. Therefore no nondecreasing
sequence under the ordering (edge count, then smaller D) can start
at this graph using moves on at most two coordinates.

## The certificate

For a fixed coordinate pair, the 128 free edges have indicators x_e.
Each square F satisfies

    sum_{free e in F} x_e ≤ 3 − number of fixed retained edges in F.

The code removes rows implied by 0≤x_e≤1. At each vertex v let
u,w denote its two free incident edges and f_v its fixed retained
degree. Introduce y_v with 0≤y_v≤1 and the additional row

    x_u + x_w − y_v ≤ 1.

Every square-free completion is represented by setting y_v=x_u x_w.
Under this assignment the variable part of the total number of corners,
sum_v binomial(d(v),2), is

    L = sum_{free e=vw} (f_v+f_w)x_e + sum_v y_v.

The omitted fixed term equals sum_v binomial(f_v,2). Since f_v≤5,
0≤L≤1408. At fixed edge count the number of corners and the defect D
differ by a constant, as follows by expanding the signed-degree
identity.

Write m for the number of retained free edges and Δ for the Hamming
distance between x and the specified graph, with 0≤Δ≤128. Maximize

    129(2048m−L)+Δ.

In comparing discrete completions, an extra edge outweighs all possible
corner differences, and an advantage of one in 2048m−L outweighs all
distance differences. If a distinct graph tied the original edge count
and defect, its positive distance would improve the objective. The
checker omits the additive constant in Δ.

For each pair the file `q7_pair_duals.json` gives nonnegative integer
multipliers λ for the rows Az≤b, where z=(x,y). Let c be the linear
objective vector. Every feasible point z in [0,1] satisfies

    cᵀz ≤ λᵀb + Σ_t max(0, c_t−(Aᵀλ)_t).

This follows by adding λ times the rows and bounding each remaining
coordinate by its interval endpoints. The checker verifies by integer
arithmetic that the right side equals the score attained by the
specified graph. All 21 certificates have denominator one. No node
enumeration or numerical package is used for verification.

From this directory run

    python -I -S verify_q7_pair_duals.py

`q7_generate_duals.py` can regenerate multipliers with SciPy. The
strict local optimum has 18 fewer edges than the known global square-free
maximum of 304 on Q7. Thus it refutes a universal two-coordinate repair
lemma for arbitrary starting graphs and leaves open any lemma restricted
to global maxima. [Zhou et al., Theorem 1.1](https://arxiv.org/abs/2611.27284v2)
