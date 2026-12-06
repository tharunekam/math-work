# Strict halves on the original residual Vega13 supports

Let w be a nonnegative vector of total mass one on the labelled thirteen-vertex graph. A half has coordinates between zero and w and total mass one half. Its cost is the sum of products of the endpoint masses over unordered graph edges. On each of the 120 original supports outside the previous C5 and F3 reductions, there is a half of cost strictly below 1/50.

## Three broad light cells

The original sources for C00, C04 and C08 contain respectively 9,428, 2,000 and 3,134 physical leaves and 138,923, 28,872 and 51,287 feasible endpoint policies. Their strictly positive products and squares are necessary zero conditions for equality. All nineteen minimal nine-vertex supports were tested at every leaf with the other four coordinates allowed to be nonnegative. When that larger cone remained possible, the check specialized to each of the literal 120 supports containing the relevant nine vertices.

This left 128 leaf/support pairs on 88 leaves. Exhaustive branching on the original positive products gave 159 homogeneous linear subspaces. Fifteen do not intersect the specified positive support. The 144 others admit the explicit physical halves in `physical-interpolants.json`. No subdivision is required. A separate standard-library verifier reconstructs the extreme rays from the literal source terms using signed minors, then checks the interpolants using integer arithmetic. The extracted original policy packets came from commit cbbbee94ce41812cf608e543fc0e3e2b54c19fbe.

Write the nonnegative extreme rays of one cone as vᵢ and Sᵢ for the sum of the coordinates of vᵢ. At vᵢ the certificate gives a filled vertex mask and a pivot. Define Yᵢ as twice the selected half. It fills the indicated coordinates at 2vᵢ, uses Sᵢ minus that assigned mass at the pivot, and vanishes elsewhere. Every capacity and total is checked. At w = Σ λᵢvᵢ, use the physical half (Σ λᵢYᵢ)/2. The coefficients of the resulting homogeneous quadratic comparison are

    Dᵢⱼ = 8 Sᵢ Sⱼ − 50 Σ_{ab∈E} (Yᵢ(a)Yⱼ(b) + Yⱼ(a)Yᵢ(b)).

All these coefficients are nonnegative. If the occupied rays together contain the claimed physical support, at least one coefficient among their pairs is strictly positive. Thus the cost is strictly less than the square of the total mass divided by 50. This argument includes every feasible boundary face of each cone.

## Other original regions

C09 closes directly at all 69 leaves for every mandatory nine-vertex support. C13 has strictly positive residual coefficients on all 91 degree-two monomials at each of its four original affine leaves. Its minimum integer coefficient and common denominator at each leaf are recorded in `strict-light-completion.json`. The small endpoint cells C01/C05, hybrid C12, the light contradiction and crown cells, all 32 heavy cells and the outer density, independence and symmetry reductions are bound to the source commits in that file.

These certificates use the original graph, its original labels, and nonnegative real weights. The exact certificate check and the original native weak-inequality integration have separate receipts. The latter proves `W113Vega13.pentagonLightVega13` in job 145844706118 of run 47513623053.

Run `python3 verify_physical_interpolants.py` from this directory. All inputs for this residual check are committed beside the script.
