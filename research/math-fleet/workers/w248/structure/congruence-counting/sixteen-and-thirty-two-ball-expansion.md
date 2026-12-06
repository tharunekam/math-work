# Signed sphere expansion in an arbitrary number of points on 16 or 32 right balls

Let Γ=PSL₂(ℤ) with the projective marks s,t,t⁻¹, Qₙ=SL₂(ℤ/n)/{±I}, and let N include the source and all actual left and right neighbors. In an injective chart hgv, where h labels at most K distinct left coordinates and v ranges over an unfolded right ball, the following bounds have no upper limit on the number of right coordinates used or the number of selected matrix entries:

| Left width K | Physical selection X | Closed bilateral expansion |
| --- | --- | --- |
| ≤16 | Arbitrary projective subset | 90·|N[X]| ≥ 181·|X| |
| ≤32 | Projective subset lying on a single true sphere of radius ≥2 | 864·|N[X]| ≥ 1733·|X| |

Both hold for every subfamily meeting the indicated sphere condition. The first transfers to any signed selection over the same chart. The second transfers when both projected multiplicity layers lie on the indicated projective sphere; in particular it applies to every purely paired original terminal. At the terminal these estimates give **90g_{D−1}≥91g_D** and **864g_{D−1}≥869g_D**, respectively. The latter coefficient is 1733−864=869.

At all sufficiently large moduli, including composite moduli of arbitrary arithmetic type, such charts through every fixed number of left steps and right radius (2.5949−ε)log n are available at a proportion 1−O(n^(−δ)) of centers. The two bounds apply simultaneously for *any* choice of up to 16 or 32 short left words h. An alternative geometric formulation allows the right-ball centers to be placed independently, with a smaller guaranteed radius. At every sufficiently large n a common exceptional set of density O(n^(−δ)) suffices for **every union of K independently placed right balls** with centers outside this set, once (2⌊K/2⌋+1)(r+1)≤(2.5949−ε)log n. Each ball can have unbounded occupancy, and its mass can differ arbitrarily from all the others. The original last-step inference requires the actual terminal support to meet the geometric hypothesis.

## Integer certificate with unbounded fiber sizes

Let f be the previously proved exact closed vertex profile of Γ:
f(0),f(1),f(2)=0,4,6 and, for i≥3, f(i) equals the entry at (i−3) modulo four in (8,10,11,12) plus 6⌊(i−3)/4⌋. List the occupied left coordinates in decreasing order of the numbers u₁≥…≥u_K of selected right locations, adding zeros. Within each fiber the closed right-neighborhood count is ≥c·uᵢ, with c=3/2 always and c=7/4 for a selection in a true projective sphere. The latter follows from the two-step predecessor potential in normalizer-clearance-and-local-spheres.md. Sorting the target fiber sizes v₁≥v₂≥… therefore gives vᵢ≥c·uᵢ.

For every j the j largest source fibers each have at least uⱼ locations. The left neighborhood of their left coordinates uses at least f(j) target coordinates. Every such target fiber receives an isometric copy of one of those source fibers; hence v_i≥u_j for i≤f(j). Put g(i)=min{j:f(j)≥i}. A valid lower bound for the total is

    sum_{i≤f(K)} max(c·u_i, u_{g(i)}),  with u_i=0 after K.

Here the individual target fibers need not arise from compatible translated copies of the same set. Sorting only their physical cardinalities gives both bounds.

Choose weights tᵢ∈[0,1] and divide each maximum between its two lower bounds with shares tᵢ and 1−tᵢ. Put T(j)=Σ_{i≤j}tᵢ and set tᵢ=0 for i>K. For a prefix occupancy vector (1,…,1,0,…) of width j the resulting linear cost is

    cT(j)+f(j)−T(f(j)).

Every decreasing list of arbitrary nonnegative integral populations is the sum of these prefixes, with multiplicities uⱼ−u_{j+1}. The following exact integer vectors give the displayed bounds for all such lists:

* K=16 uses denominator 9 and numerators 9,9,6,7,6,7,9,0,5,6,0,0,9,3,0,0.
* K=32 uses denominator 27 and numerators 27,27,20,27,16,26,27,13,20,27,0,18,16,16,27,12,3,24,0,0,27,4,0,0,16,27,0,0,4,16,0,0.

Verify each of the 16 or 32 prefix inequalities by integer arithmetic, then add it with the stated nonnegative multiplicity. RectangularProfile.lean checks the prefix arrays and lifts the resulting bounds to every finite list of arbitrary prefix multiplicities. The stand-alone verify-rectangular-profile.cjs also gives explicit integer population profiles at widths 17 and 33 for which this max-of-two-bounds calculation is strictly below doubling. These profiles describe the limit of this particular calculation; no physical terminal counterexample is inferred.

## Injectivity at generic centers over every large modulus

Fix a bound H for the marked length of the left coordinate and its neighbors. Exclude a center g if a nonscalar projective word L of marked length ≤2H has g⁻¹Lg in B_{2R}(1), where the full right neighborhood lies in B_R. More precisely range over the fixed nonidentity elements of the integral ball, which are all nonscalar modulo n for sufficiently large n. At an unexcluded g the map (h,v)↦hgv is injective on B_H×B_R in the physical quotient. Indeed an equality with distinct h gives a forbidden conjugate; with h fixed it gives equality of the two right coordinates. The bounded left coordinates lift consistently to Γ. The right ball lifts injectively for R≤2.5949log n by the all-level systole bound 2 arcosh(n/2)/log α, with α=((3+√13)/2)^(1/4).

For each fixed nonscalar L and compatible W there are at most n^(1+o(1)) signed intertwiners, uniformly in W. This works over every modulus. To see it directly, put e₀=gcd(L₁₂,L₂₁,L₁₁−L₂₂), a fixed nonzero integer (take its absolute value). At a factor pᵉ set s=min(e,vₚ(e₀)). At s<e subtract the scalar diagonal and divide by pˢ to leave a nonscalar reduction modulo p with a cyclic vector. Its centralizer algebra over ℤ/p^(e−s) is generated by that matrix, by the same cyclic basis. Its unit group has size at most p^(2(e−s)); the determinant image contains all scalar unit squares. The determinant-one fiber therefore has size at most p^(2(e−s)) times the number of unit square roots of 1 divided by φ(p^(e−s)). Lifting determinant-one matrices back to level pᵉ costs at most p^(3s). A fully scalar local factor costs at most p^(3s) as well. The product of pˢ divides the constant e₀. Chinese remaindering, the elementary root counts and n/φ(n)=n^o(1) give the stated bound. The two possible global signs cost a constant.

The compatible right words have trace in one of two fixed residues modulo n. For norm bound Z≥1 there are O_ε((1+Z/n)Z^(1+ε)) integral determinant-one matrices with this property. Count the possible integer traces, choose a diagonal entry, and factor the determined product of off-diagonal entries; when this product vanishes the two diagonal entries must both be 1 or both −1. Combine this count with Σ_{|W|≤k}||W||²¹≪bᵏ, b=31789/50, proved in half-word-index-and-exact-prefix.md. Cutting at Z=min(b^(k/22),(n bᵏ)^(1/23)), and using |Qₙ|≥n³/4, gives exceptional fraction

    n^(−2+o(1)) [exp(ν₁k)+n^(−21/23) exp(ν₂k)],
    k=2R, ν₁=log(b)/22, ν₂=2log(b)/23.

Every compatible modular word has at least one shortest integral lift in this counting ball. The left word set is finite and independent of n. These exponents are strictly negative for R≤(2.5949−ε)log n. No field assumption was used. For fixed R there are only O_{H,R,ε}(n^(1+ε)) exceptional centers. The same composite-level argument extends the single-ball three-disjoint-left-images factors 9/2 and 19/4 from prime to general large levels.

## Independently placed right balls

Join distinct centers gᵢ,gⱼ if d(λgᵢ,μgⱼ)≤2(r+1) for any two λ,μ∈{1,s,t,t⁻¹}. Closed bilateral neighborhoods from different components are disjoint. In one component on k≤K centers, choose the midpoint vertex of a longest path in a spanning tree. Its tree radius τ is at most ⌊k/2⌋. Starting with this root g, tracking the left words along the tree writes gᵢ=hᵢ g vᵢ, with |hᵢ|≤2τ and |vᵢ|≤2τ(r+1). Each tree edge contributes at most two left letters and at most 2(r+1) of right error. Left multiplication is an isometry of the right metric, so errors add.

Consequently the entire closed bilateral neighborhood is represented with left radius H=2τ+1 and right radius R=(2τ+1)(r+1). The source itself has at most k possible left words, even if some words coincide. Assuming all proposed centers are outside the exceptional set permits any chosen tree root to use its injective chart. The previous inequalities now apply in each component and add over the disjoint target sets. No estimate on the number, spatial arrangement or multiplicities of individual terminal matrices inside the balls enters the proof.
