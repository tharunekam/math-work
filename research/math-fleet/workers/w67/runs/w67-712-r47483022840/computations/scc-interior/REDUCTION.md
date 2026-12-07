# Interior reduction for the bipartite square-cover inequality

Let G be a finite bipartite tournament with parts A and B. Empty parts are allowed. Let C be a collection of three-element vertex sets such that every alternating directed square contains a member of C. Give every vertex a nonnegative real weight pᵥ. Define

    L = Σᵥ pᵥ,
    Uᵥ = Σ_{v→w} p_w,
    M = Σ_{c∈C} ∏_{v∈c} pᵥ,
    Mᵥ = Σ_{c∈C,v∈c} ∏_{w∈c\{v}} p_w,
    P_t = 3Σᵥ pᵥ(t−Uᵥ)₊²+6M.

The target block inequality is P_t≥t₊³−(t−L)₊³. Missing ordinary faces in a tetrahedron-free complemented orientation give such a collection C.

If a counterexample exists, choose one with the fewest positive-weight vertices across all finite examples. Normalize t=1. The reductions below produce a counterexample on the same number of vertices satisfying every condition in the final section.

## Scaling, small mass and clipping

For t≤0 the right side of the target is zero. For t>0 divide every weight by t and divide the inequality by t³. Write a and b for the two part masses, so L=a+b and ΣᵥpᵥUᵥ=ab.

If L≤1, every Uᵥ≤1. Expanding the squares gives

    P₁−[1−(1−L)³]
      =3L²−L³−6ab+3ΣᵥpᵥUᵥ²+6M
      ≥(3/2)L²−L³≥0.

For 1≤L≤2, use the scalar inequality (1−u)₊²≥3/4−u for u≥0. It yields

    P₁≥(9/4)L−3ab≥(3/4)L(3−L)≥3/2.

Every counterexample therefore has L>2 and P₁<1.

If pᵥ>1, replace it by 1. Every vertex u with u→v has Uᵤ≥1 both before and after the replacement, so its residual remains zero. The v term and every missing-face product weakly decrease. Other terms stay equal. The new L is at least 1. Repeating this operation gives a counterexample in the unit cube.

## A compact minimizer

Fix the finite G and C obtained after clipping. Minimize the continuous function P₁ on the compact set

    {p∈[0,1]^V : Σᵥpᵥ≥1}.

Its minimum is below 1. The small-mass argument excludes L=1. A zero coordinate could be deleted without changing P₁ or L, and the remaining collection still covers every alternating square on the retained vertices. Minimality of the original positive support excludes this event. Thus every coordinate of the chosen minimizer is positive and L>1.

The function P₁ is continuously differentiable, including at Uᵥ=1, because x↦x₊² is continuously differentiable. Put rᵥ=(1−Uᵥ)₊. Direct differentiation gives

    ∂P₁/∂pᵥ
      =3rᵥ²−6Σ_{u→v}pᵤrᵤ+6Mᵥ.                 (1)

## Removing a unit-coordinate boundary

Suppose a coordinate pᵥ equals 1. Every u→v has rᵤ=0. Hence (1) is 3rᵥ²+6Mᵥ≥0. Decreasing pᵥ a sufficiently small amount preserves feasibility, so minimality also gives this derivative ≤ 0. Consequently rᵥ=0 and Mᵥ=0.

Let O be the outneighbours of v and I its inneighbours, both in the opposite part. Let s=Σ_{u∈O}pᵤ=Uᵥ≥1. Delete v and all of I, retaining their complementary induced bipartite tournament. For each retained w in the part of v, define

    A_w = Σ_{u∈O,u→w}pᵤ,
    D_w = Σ_{z∈I,w→z}p_z,
    C_w = Σ_{u∈O,w→u}pᵤ = s−A_w.

The old outgoing mass of w is C_w+D_w and its new outgoing mass is C_w. For u∈O with u→w and z∈I with w→z, the four vertices form the directed square v→u→w→z→v. All weights are positive and Mᵥ=0, so none of its three faces through v belongs to C. Its opposite face {u,w,z} must belong to C. These forced faces are distinct as w,u,z vary, and all meet I. If M′ is the missing mass after deletion, then

    M−M′≥Σ_w p_w A_wD_w.                       (2)

For A,D≥0 and x≤A, the elementary scalar loss inequality is

    x₊²−(x−D)₊²≤2AD.                          (3)

Indeed 0≤x₊−(x−D)₊≤D and x₊+(x−D)₊≤2A. Multiplying proves (3).

Apply (3) with x=1−C_w. Since s≥1, x=A_w+1−s≤A_w. The increase of the variance term at w after deletion is therefore at most 6p_wA_wD_w. The outgoing masses of retained vertices of O stay equal. The deleted vertices all have zero residual, including v and every vertex of I. Equation (2) pays for the entire increase, giving

    P₁(original)≥P₁(retained).

The retained mass is at least s≥1 and its positive support is strictly smaller. If its mass is 1, the small-mass bound contradicts P₁<1. If its mass is greater than 1, it is a smaller counterexample. Both possibilities contradict the chosen minimality. Every coordinate of the compact minimizer is therefore strictly less than 1.

## Stationarity and quantitative restrictions

The minimizer lies in the open cube and satisfies L>1, so every derivative in (1) is zero. Continuous differentiability makes these identities valid on every wall Uᵥ=1. Define

    D₁=Σᵥpᵥrᵥ,        D₂=Σᵥpᵥrᵥ².

For every v, Uᵥrᵥ=rᵥ−rᵥ². Also ΣᵥpᵥMᵥ=3M. Multiplying (1) by pᵥ and summing gives

    9D₂−6D₁+18M=0,
    P₁=3D₂+6M=2D₁<1.                          (4)

In particular D₁<1/2, D₂<1/3 and M<1/6.

Since rᵥ≥1−Uᵥ,

    D₁≥L−ab,
    (a−1)(b−1)=ab−L+1≥1−D₁>1/2.              (5)

If a>1≥b then D₁≥a+b−ab=1+(a−1)(1−b)≥1, contradicting (4). If both part masses are at most1, the already proved small-mass case applies. Thus a>1 and b>1. Equation(5) yields

    L=a+b≥2+2√(1−D₁)>2+√2.

At the stationary point each marginal identity can also be written

    Mᵥ=Σ_{u→v}pᵤrᵤ−rᵥ²/2≥0.

The value M is positive. If it were zero, positivity of all weights would imply C is empty. The tournament would have no alternating directed square. A shortest directed cycle in a bipartite tournament has length four, because a chord of any longer cycle creates a shorter directed cycle. Thus the orientation would be acyclic. Remove sinks successively. If S is the total previously removed mass, every current sink has old outgoing mass at most S. The scalar bound 3p(1−S)₊²≥(1−S)₊³−(1−S−p)₊³ telescopes to P₁≥1, a contradiction.

The equality D₂=0 would force every residual to vanish, and then (4) would force M=0. Consequently every vertex-minimal counterexample admits a compactly chosen representative with

    0<pᵥ<1,
    a>1, b>1, (a−1)(b−1)>1/2,
    L>2+√2,
    0<D₁<1/2, 0<D₂<1/3, 0<M<1/6,

and all the exact stationarity identities above.

## Cover minimality

One may choose the cover to minimize P₁ jointly with the weights on this fixed finite orientation. There are finitely many covers. Any missing face that can be restored while retaining coverage has positive weight and its restoration strictly lowers P₁. Thus every missing face in such a representative has a private alternating square whose other three faces are present. Fixing the chosen minimizing cover preserves the compact-minimum argument and all derivative conclusions.

The generic argument is the proof above. The supporting standard-library script checks the scalar identities in rational arithmetic, the weighted gradient identity, and the boundary-deletion charge on exact finite square covers. The global square-cover inequality for arbitrary finite support remains the subsequent target.
