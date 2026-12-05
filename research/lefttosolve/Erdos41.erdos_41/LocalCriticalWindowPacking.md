# Critical local concentration away from the origin

Fix a set A of nonnegative integers with unique unordered triple sums, including repetitions. Write N(H) for the number of its elements in [0,H]. The following estimate controls dense clusters even when their centers move independently between scales. It uses only a lower bound for N(H) at the physical widths that are tested.

## A finite common-width inequality

For any nonnegative integers L,H, take finite pairwise disjoint subsets B_i of A above L, each of diameter at most H, and let n_i be their sizes. Then

    N(L) ∑_i binom(n_i,2) ≤ L+H.                                      (1)

Indeed take all (y,z) in a common B_i with y<z. There are exactly the stated sum of binomial coefficients because no ordered pair is counted twice. For each x in A∩[0,L], the integer x+z−y belongs to [1,L+H]. The map (x,y,z) ↦ x+z−y is injective: the opposite-signed entry is distinct from the other two, which are ordered x<z. This is exactly the verified theorem `Erdos41.short_difference_packing` in `SignedPacking.lean` applied to the union of the within-cluster pairs.

In particular if N(H)≥c H^(1/3) and H≥1, then

    ∑_i [(n_i−1)_+ / H^(1/3)]² ≤ 4/c.                                 (2)

Use L=H and (n−1)_+² ≤ 2 binom(n,2) including n=0,1. The intervals defining different clusters may have arbitrary lengths up to H and arbitrary locations above H.

## Finite count of shells with many concentrated resolutions

Use value shells S_k=A∩[2^k,2^(k+1)), k=k₀,…,k₀+K−1. Choose 1≤J≤k₀. For 1≤j≤J put H=2^(k−j), and define

    E_(k,j) = H^(−2/3) max ∑_I (|S_k∩I|−1)_+².

The maximum ranges over finite families of disjoint intervals of diameter at most H. Each shell is finite, so a maximum exists. Assume N(H)≥cH^(1/3) at the dyadic physical widths occurring in these tests. Then

    ∑_k ∑_(j=1)^J E_(k,j) ≤ (4/c)(K+J−1).                            (3)

For each fixed h=k−j choose maximizing families in all corresponding shells. Their occupied subsets are mutually disjoint across shells, and all their elements exceed H=2^h since j≥1. Thus the sum of E_(k,j) along that diagonal is at most 4/c by (2). The integer h ranges from k₀−J through k₀+K−2 inclusive, giving (3).

For example suppose ηK shells each have at least θJ resolutions where some interval contains at least 1+δ H^(1/3) shell elements. Then

    η ≤ 4(K+J−1)/(c K θ J δ²).                                          (4)

The center of the interval may depend on both k and j. Multiple disjoint dense clusters at a resolution are charged separately in (3). This rate also applies to a family of finite rows: only a verified prefix count N(2^h) is needed for each physical width. In particular this gives an explicit obstruction to models repeatedly placing origin-sized concentrations inside positive shells over growing resolution bands.

## Uniform stationary tangent consequence

For the normalization and stationary laws in `StationaryTangents.md`, a typical tangent μ has finite 2/3-energy on each positive compact interval J. Put

    P_j = sup ∑_I μ(J∩I)²,

where the intervals I are disjoint and of diameter at most 2^(−j). Then

    ∑_(j≥1) 2^(2j/3) P_j < ∞.                                           (5)

Indeed each sum is bounded by (μ|J × μ|J){|u−v|≤2^(−j)}. At 0<d=|u−v|, the sum of 2^(2j/3) over j with d≤2^(−j) is at most a constant times d^(−2/3). Finite energy gives no diagonal atoms; integrate the geometric bound by Tonelli. The expectation of (5) is finite under each stationary law as well.

In particular, uniformly over all intervals of length r in any positive compact region, μ(I)=o(r^(1/3)). The stronger square summability in (5) excludes μ(I_j)≥δ 2^(−j/3)/√j on a set of resolutions with divergent harmonic sum, even for drifting centers. The origin, however, satisfies μ([0,r])≥c₀r^(1/3) at every scale in the positive-lower-critical-density setting.

Consequently μ cannot locally dominate any positive affine image of its mass at the origin if that image starts at a positive point. More precisely, if a,t,w,ε>0 and μ≥w (x↦a+tx)_*(μ|[0,ε]) locally near a, then μ([a,a+r])≥w c₀(r/t)^(1/3) for all sufficiently small r, contradicting (5). The conclusion also holds for a reflected copy with an endpoint a>0. It excludes graph-directed candidate profiles whenever a positive-weight finite composition places a copy of the critical origin state inside a positive shell. The estimate permits interior mass of order r^(1/3) on a sparse set of relative scales under the finite shell count (4); the square summability assertion (5) applies to stationary tangents.

These concentration restrictions leave open what happens for general cubic-density B₃ sequences with no copied origin branch.
