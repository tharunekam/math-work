# Optimal global half-prefix deletion at fixed physical width

Let A be any ordinary B₃ subset of the positive integers, finite or infinite. For a fixed integer width T≥1, number the cells [1,T],[T+1,2T],… starting at 1. There is a single deletion of at most

    Σ_{k≥1} floor(sqrt(2(3T−2)/k³)) ≤ ζ(3/2) sqrt(2(3T−2))

**actual sites of A** after which at most r cells are occupied among the first 2r, simultaneously for every integer r≥1. The deleted sites can be taken to be all sites of finitely many whole cells. Different endpoints do not require different deletions. The order sqrt(T) cannot be improved uniformly.

## Exact finite weighted optimization

For any nonnegative integer cell weights n_i, let N_s(k)=#{i≤2s:n_i≥k}. Among modifications through the first 2R cells that retain at most s cells of positive weight in each prefix 1,…,2s, the minimum number of discarded sites is exactly

    Σ_{k≥1} max(0, max_{s≤R}(N_s(k)−s)).

Process the cells in successive pairs. After pair r keep r cell labels by discarding one minimum-weight label from the previously retained r−1 cells and the two new ones. Ties are arbitrary. A zero-weight retained label has no effect on the support. All earlier prefix constraints persist, because subsequent edits only remove labels from an earlier prefix.

At level k the number of discarded heavy labels after a step is its previous number, unless there are more than r heavy labels in the r+1 candidates. In that case the discarded minimum is heavy and their count falls by one. Consequently the number of permanently discarded heavy labels after step r is the maximum of its previous value and N_r(k)−r. Summing over k gives the displayed upper bound. Every feasible modification must discard at least N_s(k)−s heavy labels from each prefix. This proves simultaneous optimality for every threshold, including integral site cost. Partial deletions of a nonempty cell cannot improve a support constraint unless they empty it.

## Applying the original signed Schur bound

For a true parent, the exact product budget and upper-half Schur inequality imply

    (3E_s(k)²−E_s(k)) k³ ≤ 4(3T−2),    E_s(k)=max(0,N_s(k)−s),

for every s,k. Use PositivePrefixSchurCells for the translation T−1 between the actual positive cells and homogeneous Schur indices. Since 3E²−E≥2E² for integer E≥0, the maximum threshold deficit across *all* s is bounded by the summand in the first display. At each finite step the same site-deletion bound holds. The discarded positive-site sets are increasing and their cardinalities are uniformly bounded, so their infinite union is a finite site deletion with the stated simultaneous property. This argument also gives the exact value Σ_k sup_s E_s(k) for the infinite weighted optimization. The estimate ζ(3/2)<3 follows by comparing its tail to the integral from 1 to infinity of t^(−3/2).


## What follows already from a single interval

There is a shorter independent proof of the square-root order. Write m=|A∩[1,2rT]|. All unordered triples with repetition give distinct sums in [3,6rT]. Hence m³≤36rT. If more than r cells are occupied then r<6sqrt(T). Delete all sites up to the last violating endpoint; its prefix count is at most 6sqrt(T). Every subsequent prefix already meets its capacity. This argument even gives a somewhat smaller absolute upper constant than summing the preceding pointwise estimates.

The same local packing recovers the threshold decay order. If r+d cells carry ≥k sites, then k³(r+d)³≤36rT. Since 4(r+d)³−27rd²=(r−d/2)²(4r+16d)≥0, we get d²k³≤16T/3. Sharper single-interval B₃ diameter bounds improve this constant. Thus the square-root order and its k^(−3/2) threshold exponent are not new consequences uniquely requiring the Schur argument. The exact whole-profile deletion minimum, the simultaneous threshold-optimal algorithm, and the matching genuine-donor lower construction are the independent finite conclusions here. The earlier all-threshold *joint sum over many separated scales* in ExactUpperHalfSchurCells is a different restriction which the one-interval estimate does not supply.

## Matching true B₃ examples

Fix any prime q≥17. In base B=3q, take the q sites

    t + B (t² mod q) + B² (t³ mod q),     0≤t<q.

Their diameter is less than 10 q³. Equal three-term sums imply equality of all three power sums modulo q, since no coordinate sum reaches B. Newton's identities in characteristic q>3 recover the elementary symmetric functions of three roots. Thus this integer donor is genuinely B₃, with repetitions allowed.

Choose a prime 30q³<P<60q³ by Bertrand's postulate. Three integer sums of donor sites are smaller than P, so the donor is also B₃ modulo P. Uniformly choose an invertible affine transformation over F_P, take representatives in [0,P−1], then add one. Every resulting positive row remains B₃. The images of any two distinct sites are uniform on the ordered distinct residue pairs.

Put r=floor(q/8) and T=floor(P/(2r)). Each of the first 2r physical cells has the same mean occupation λ=qT/P≥3 and variance at most λ, since sampling the uniform affine map gives nonpositive pair covariances for membership in a given cell. Thus the probability it is empty is ≤1/λ≤1/3. Some affine image occupies at least 4r/3 cells, forcing deletion of at least r/3 sites at this horizon alone. Since r≥q/16 and T≤480q², the deletion cost is at least sqrt(T)/1056. This proves sharpness of the exponent on true finite rows of cubic diameter.

The finite regression compares the greedy optimal cost to 826,686 feasible subset choices across all 6,561 eight-cell weight vectors with entries 0,1,2. It independently recomputes all 51,758 threshold maxima reached during these and the planted donor tests. Seven explicit affine examples are checked by exhaustive unordered triple sums of both the donor and its transformed row; the largest has 121,485 distinct triple sums. This is a paper and exact-arithmetic consequence. The original unrestricted liminf and the analytic source's new Lean kernel checks remain open.
