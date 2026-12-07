# Exact integral entry moments and a 2.67648 exponent for fixed directions

Let Γ=PSL₂(ℤ) have the original projective marking s,t,t⁻¹. For p≥1 write E_p(d) for the sum of |a|^p+|b|^p+|c|^p+|d'|^p over all radius-d matrices (a,b;c,d') in Γ. The sum is independent of the choice of signed representative. The entrywise first and Frobenius-square second moments have the exact rational series

    Σ E₁(d) zᵈ = (2+4z+4z²+2z³+2z⁴+2z⁵) / (1−2z−z⁴),
    Σ E₂(d) zᵈ = (2+2z+2z²+2z³−2z⁵−4z⁶−2z⁷)
                  / (1−3z+z²−3z⁴+z⁵+z⁶).

Thus the exact initial second moments are 2, 8, 24, 66, 180, 494, 1360, 3750. At radius 23 the value is 41,755,402,742. The exponential growth parameter ρ₂ lies strictly between 2.75685542 and 2.75685543.

## All positive integer moments

Write L=(1,1;0,1) and J=(0,1;1,0), so the lower positive shear is J L J. Use the [exact four endpoint charts](integral-four-endpoint-distance.md). At each node normalize its matrix X by right-multiplication by J if the preceding shear was lower, leaving it as is if it was upper. There are two oriented initial charts, with normalized initial matrices I and SJ. Each has absolute coordinate data I, up to signed permutations, and near-endpoint depth zero. On either normalized chart the next shear is one of:

    X ↦ X L     at near-depth cost 1 (same type),
    X ↦ X J L   at near-depth cost 2 (switched type).

The edge-distance pair recurrence gives these costs for the initial step as well. The other endpoint has depth one greater than the near endpoint and the same absolute entry moment, since the two signed matrices differ by right rotation. Nonempty positive cores occur in just one of the two charts and their two right endpoints enumerate distinct normal forms. The empty initial edge is counted twice and must be subtracted once.

For a normalized matrix, a row has constant coordinate sign. Its nonnegative absolute pair (u,v) goes to (u,u+v) at unit cost, or to (v,u+v) at cost two. Track the row basis u^(p−j)v^j, j=0,…,p, summing over both rows. Define matrices U,V by

    (U x)_j = Σ_{k=0}^j binom(j,k) x_k,
    (V x)_j = Σ_{k=0}^j binom(j,k) x_(p−j+k).

Put e=e₀+e_p. The initial vector is e, and the total entrywise p-th moment is eᵀx. In the ring of formal power series the exact answer is

    Σ E_p(d) zᵈ = (1+z)[2 eᵀ (I−zU−z²V)⁻¹ e − 2].

The last two is the moment of the duplicate uncontinued edge. This proves rationality for every positive integer p. Substituting p=1,2 and taking the displayed finite inverses gives the explicit fractions above.

The second denominator is strictly decreasing on 0≤z≤0.37: its derivative is at most −3+2·0.37+5·0.37⁴+6·0.37⁵<0 after dropping its negative cubic term. It crosses zero between the reciprocals of the two stated rational bounds for ρ₂. The numerator is positive there, by direct bounding of its terms. Nonnegative coefficients and the positive sum-matrix transfer imply the power series radius is this first positive pole (equivalently use Pringsheim's theorem). In particular the full integral ball of radius m has total squared Frobenius norm O(poly(m) ρ₂^m).

## Consequence for a uniform marked-distance census

Fix determinant-one integral matrices L,R independent of n. Consider the [exact primitive-row join](primitive-line-join.md) giving all n original projective distance cutoffs M on the line L t^k R mod n. Directly enumerating the matching halfword pairs, without any fast multiplication, now costs

    Õ(n + φ^m + ρ₂^m / n²),    m=⌈M/2⌉,

for M=O(log n). The even-cost distinction between the two halfball radii changes only constants in this estimate. The implementation may use a sparse row index or deterministic sorting; the dense table in the initial JavaScript demonstration occupies O(n²) entries and can instead use the sparse indexing illustrated in the [adaptive kernel](primitive-line-kernel.mjs).

To prove it, charge every matched pair to the member with the larger integral Frobenius norm, measured after multiplying by L⁻¹ or R as appropriate. If that maximum is H, the other matrix has one prescribed modular bottom row, up to sign, and entries bounded by H. There are O((1+H/n)²) candidate literal integral bottom rows by counting each coordinate in the box. For any one such row all the possible opposing matrices differ by left multiplication by an integral translation t^j. Comparing two such matrices gives |j|≤2m+2 max(|L|,|R|), because t^j has integral marked distance |j|. Thus the number of possible partners charged to that member is O_{L,R}((m+1)(1+H/n)²). Summing over both halfballs, and using the fixed multipliers to bound H² by a constant times the original squared Frobenius norm, gives the asserted complexity. The additional n covers output.

The [uniform radius bound](volume-profile/circle-average-and-logarithmic-radius.md) puts every signed median and mode below (9.223+o(1))log n. Through that radius the new fixed-chart exponent is at most

    max(1, 9.223 log(φ)/2, 9.223 log(ρ₂)/2 − 2) < 2.676481.

This improves the 2.71911 bound for unrestricted modular input matrices L,R at the fixed integral directions used by the terminal certificates. A second fixed chart with left factor sL handles the different signed lift at pure translations when n>2.

## Independent verification

The verifier expands the two explicit rational series and the matrix transfer through radius 70. It also performs a separate ordinary integral marked breadth-first search, canonicalizing only the overall matrix sign, and matches the first five moments on all 21,886 distinct integral elements through radius 17. An additional pass using the endpoint enumerator independently compared the second moment at every rank through radius 23. The two rational bounds on the pole are checked by exact integer signs.

    node geometry/verify-integral-entry-moments.mjs
