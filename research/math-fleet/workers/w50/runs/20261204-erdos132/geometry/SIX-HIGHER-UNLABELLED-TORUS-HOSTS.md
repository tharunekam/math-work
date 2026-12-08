# Six normalized models for all higher-dimensional six-point circular hosts

Each of the 174 higher angular sections can be rotated, relabelled and, if necessary, reflected into one of the following six monomial point sets on the unit circle. The parameters u,v range over that circle. It is enough to grade the full parameter torus of each displayed family; angular order restrictions may be imposed afterward. Distinct points and the specified number of chord lengths are still required.

| Representative | Six sites | Generic chord squares | Angular sections |
|---|---|---:|---:|
| 0 | 1,u,u²,u³,uv,u²v | 8 | 45 |
| 1 | 1,u,u²,u³,u²v,u/v | 8 | 48 |
| 4 | 1,u,u²,uv,u²v,u/v | 8 | 40 |
| 9 | 1,u,v,uv,−u,−v | 8 | 11 |
| 3 | 1,u,u²,v,uv,u²v | 7 | 29 |
| 15 | 1,u,v,−1,−u,−v | 7 | 1 |

In the last row the displayed u,v are independent characters of the original chart: the original points are ±1, ±V⁻¹ and ±UV⁻¹ and the map (U,V)↦(V⁻¹,UV⁻¹) is unimodular.

A chart gives six exponent triples P=(x,y,j) representing points ζ_h^j U^x V^y, h∈{1,2,4}. Choose an origin pin A and two pins with exponent differences B,C from A whose integral determinant is ±1. Such a primitive frame exists in every chart. Rotate by the reciprocal of the origin pin and use the two ratios for B,C as the new torus variables. They define an invertible character change on the whole circle torus, including their fixed phases. If an exponent pair decomposes as mB+nC, the normalized point is the first ratio to the power m times the second to the power n times ζ_h^(j−j_A−m j_B−n j_C), where j_B,j_C here denote the phase differences. Record the residual phase as an integer modulo four by multiplying by 4/h. Reflection allows simultaneous conjugation of all residual phases, and leaves the two free variable coordinates surjective. Sort the six normalized rows lexicographically and take the smallest representation over all primitive frames and permitted signs. Every identical representation gives explicit mutually invertible maps on the full two-torus, so the chart membership statements hold off and on its lower-dimensional loci as identities of point sets.

The h=4 charts can contain a fourth root in a free coordinate with only a sign left on the physical set. Likewise one h=2 family has no residual torsion. Comparing the normalized phases in a single common cyclic group is essential to the six-form census. The reduction claims that six forms cover all charts under this explicit equivalence. It does not use a uniqueness of representations under arbitrary site-dependent identifications.

The exact frame for each chart, its permitted phase sign and the final permutation appear in `six-higher-unlabelled-torus-hosts.json`. The checked enumeration is reproduced by `node six-higher-unlabelled-torus-hosts.js`. The first four classes cover 144 higher sections with eight old squares. The last two cover 30 with seven old squares, which allow one newly appearing distance elsewhere.
