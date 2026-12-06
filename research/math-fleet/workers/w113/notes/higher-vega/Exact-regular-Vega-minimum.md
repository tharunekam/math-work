# The exact minimum for the positive regular blow-up of every Vega graph

For every integer i≥2 the original graph Υᵢ⁰⁰ with its positive degree-regular probability weighting qᵢ has minimum unordered half energy exactly

    m(qᵢ) = (3i−2)(9i−7) / [2(27i−19)²].

In particular the attainable densities at indices 2,3,4,5 are 22/1225, 35/1922, 145/7921 and 247/13456 respectively, and the limit is 1/54. The construction in Uniform-regular-segments.md gives the upper bound at every index. The lower proof here covers all real half allocations and infinitely many indices using one exactly checked, two-variable quadratic certificate. The thirteen-vertex case also has its original native Lean minimum receipt.

## A circle and two matchings inside the core

Write k=i−1. Remove the two unit-capacity core positions 0 and 2i−1, retaining them as distinguished exterior vertices s,t for purposes of this calculation. The ordinary positions now lie in three consecutive blocks A′,B′,C, all of length k and uniform capacity 3. Number positions inside these blocks from 0. The core edge relations are

* A′ᵤB′ᵥ for u<v,
* B′ᵤCᵥ for u≤v,
* CᵤA′ᵥ for u≤v.

Thus the ordinary induced graph is the circulant on 3k positions with forward differences k+1,…,2k−1, together with the two matchings A′ⱼCⱼ and B′ⱼCⱼ. This follows directly by substituting the original labels A′ᵤ=1+u, B′ᵤ=i+u, Cᵤ=2i+u into the cyclic difference rule. The distinguished s sees every ordinary B′ and the distinguished t sees every ordinary A′. They are adjacent to each other. Each retains its assigned original pair of ring neighbors.

Assume i≥3 and set τ=1/k. Scale all original capacities by 3k. Each ordinary block then has capacity 1, and an individual ordinary vertex has capacity τ. The four heavier ring vertices have capacity 1+τ/3, the two lighter ones have capacity 1, and the poles and both distinguished vertices have capacity τ/3. A half has total selected mass H=9/2+4τ/3. Write x for its ordinary core mass, in [0,3], and a,b,c for the three ordinary block contributions, of sum x.

The interval rearrangement in Exact-uniform-Vega-profiles.md applies to the ordinary circulant. Its adjacency is nondecreasing with circular distance. For an integral number y of selected ordinary vertices the edge count is J(y−k−1)−J(y−2k), with J(z)=z₊(z₊+1)/2. Fractional y gives linear interpolation. After multiplying by τ² and setting y=x/τ, its energy is bounded below by

    φ(x,τ) = 0                               for 0≤x≤1+τ,
             (x−1−τ)(x−1)/2                 for 1+τ≤x≤2,
             (1−τ)(2x−3)/2                  for 2≤x≤3.

On the middle interval the linear interpolation of the convex quadratic is at least the quadratic itself. On the last interval the difference of triangular numbers is affine, so equality holds for the circulant contribution at its interval minimum.

If two associated ordinary vertices have selected masses u,v in [0,τ], then uv≥τ(u+v−τ) and uv≥0. Summing over each matching yields the further lower bound

    τ[(x−1−a)₊ + (x−1−b)₊].

These estimates do not require the three ordinary block sums to be attained by the same rearrangement.

## Eliminating the three block masses

Use z₀,…,z₉ for the selected masses on the six ring vertices, poles, and distinguished vertices s,t. Their mutual energy is

    Eₑ(z)=Σ_{j=0}⁵ zⱼ(z_{j+1 mod 6}+z_{6+(j mod 2)})+z₆z₇
            +z₈(z₀+z₃+z₉)+z₉(z₁+z₄).

The three prices per unit of selected ordinary mass from exterior edges are pₐ=z₀+z₃+z₉, pᵦ=z₁+z₄+z₈ and p꜀=z₂+z₅. Put f=min(1,(x−1)₊). To minimize pₐa+pᵦb+p꜀c plus the matching lower bound over block masses, start with the constant 2τ(x−1)₊ and fill a total of x in order of increasing price from the following five intervals:

| Capacity | Price |
| ---: | --- |
| f | pₐ−τ |
| 1−f | pₐ |
| f | pᵦ−τ |
| 1−f | pᵦ |
| 1 | p꜀ |

This is exact minimization of the lower expression: the first f units of each of A′ and B′ decrease its matching penalty at rate τ. In particular no assumption about the selected positions within an ordinary block is used. Denote the resulting five-interval cost, including its constant, by D(x,τ,z).

For a fixed ordinary selection the true energy is concave or affine when mass is moved between two unsaturated exterior coordinates. By choosing cheaper endpoints we can restrict to an exterior profile where all but one capacity are zero or full, preserving the total. Choose its possible pivot p and the full subset of the other nine distinguished vertices. Its pivot value is H−x minus their total. Thus all exterior selections z are affine in the two variables x,τ. There are 10·2⁹=5120 possible charts, with the two inequalities that the pivot lies in its own capacity interval.

## A compact rational certificate for every integer index

The checked inequality, on the entire continuous rectangle 0≤τ≤1/2, 0≤x≤3 restricted to the respective exterior chart, is

    φ(x,τ)+Eₑ(z)+D(x,τ,z) ≥ (3+τ)(9+2τ)/18.

The endpoints τ=1/k with k≥2 are all covered. To verify the certificate, first split at x=1,2, x=1+τ and the possible changes of which interval receives the last mass. Within 1≤x≤2 each cumulative capacity has the form u(x−1)+v(2−x)+w with 0≤u,v≤2 and w∈{0,1}; enumerate all their intersections with x. Outside that strip the cumulative capacities are integers. Split also at each equality between two of the five affine prices. On each resulting polygon the difference in the inequality is a quadratic polynomial. The companion Python verifier constructs these polygons from the complete labelled graph data and checks the difference after multiplying by 36. It uses integers throughout, including at lower-dimensional chart boundaries.

Specifically, vertices are rational homogeneous triples (X,Y,D) with D>0. Every vertex sign is checked directly. On an edge between two such triples P,Q the homogeneous quadratic takes the form Aλ²+Bλμ+Cμ² for λ,μ≥0. It is nonnegative there if A,C≥0 and either B≥0 or B²≤4AC. The verifier tests exactly these inequalities. An interior minimum that is strictly lower than all boundary values would have positive definite Hessian: in the singular semidefinite case a null direction reaches the boundary at the same value. For positive definite Hessian the verifier computes the unique stationary point by the integer determinant formula, checks whether it is in the polygon, and tests its sign. Intersections and polygon orientations use exact integer determinants. These tests give a certificate for each full polygon and for its boundary.

Undoing the scale 3k turns the right side into (3i−2)(9i−7)/2 in original integer mass units. Dividing by (27i−19)² proves the lower bound for qᵢ. The explicit regular matching half attains it. At i=2 the full exact endpoint enumeration in verify_uniform_regular_segments.cpp gives 22/1225 (also accepted natively in run 47678565724 for the original Vega13), which is the same formula. The proof concerns these regular weights on the original graph. A homomorphic pullback always inherits the upper bound; missing edges can decrease its minimum.

## Exact minimum on a whole interval of prescribed masses

Put h=3i−2, r=3h, N=27i−19, H=N/2 and E*=h(H−r). In the unnormalized integer capacity units write e(s) for the least energy at selected mass s. The same certificate gives

    e(s) ≥ E*+h(s−H) for H≤s≤N,
    e(s) ≥ E*+2h(s−H) for 0≤s≤H.

Both lower bounds are attained throughout |s−H|≤(3i−5)/2. In particular this gives the exact central profile on [12i−7,15i−12], including the two integral bisection sizes for odd N. At H the normalized formula also takes the simple form (1−1/N−2/N²)/54. It increases strictly with i.

Here is the additional verification. Minimize the defect E−h(s−r) over selections of mass at least H. With the ordinary allocation fixed, varying any single exterior coordinate makes this objective affine. At a minimizing endpoint either the mass becomes H, already proved, or that exterior coordinate is saturated at zero or full. Iterating leaves only binary exterior charts. Their domain is the same rectangle with the additional linear constraint that the sum of ordinary and exterior mass is at least the half. The required right-hand side in the scaled inequality increases by (1+τ/3) times this excess. Direct exact polygon verification checks all 1,024 binary exterior charts, 912 of them feasible, in 4,296 quadratic regions. The half-mass certificate used 17,372 regions. The two certificates together perform 76,064 vertex sign tests and 76,064 complete edge tests; none of their positive-definite stationary points lies in the interior of a region. For i=2 use the known half bound and the same coordinate endpoint argument on all thirteen vertices. The 4,096 binary selections on or above the half satisfy E≥4(s−12), as the verifier checks.

Regularity gives E(S)−E(q−S)=r(s−H) for every fractional selection, since the cross terms cancel. This gives the stated second lower bound by complementing. For H≤s≤r+2(3i−3)=15i−12, take the full independent set comprising block B and exterior 0,3, of total r. Fill s−r from exterior 2 and 5. The contribution per unit is h, so the first bound is exact. Complementation supplies the matched lower range. Integral s in this central range yields an actual s-vertex subset in the integer-weighted blow-up by taking whole vertices in each cluster.

In the regular limit graphon the same two affine profiles give exact normalized minimum 1/54+2(s−1/2)/9 for 4/9≤s≤1/2 and 1/54+(s−1/2)/9 for 1/2≤s≤5/9 (here s is a proportion). One may either take τ=0 in the polygon certificate or pass to the limit using the explicit ordered L¹ comparison in Sharp-regular-Vega-limit.md. The limiting matching selections attain these bounds.
