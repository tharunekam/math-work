# Sharp four-term shift counts for the full pair-sum set

Let F be a finite integer B₃ set of size n≥2, S=F+F with repetitions allowed and D=F−F. For t≠0 set r(t)=# {z∈S : z−t∈S}. Then

    r(t)=n                                      if t∈D,
    3r(t)≤2n+1_(t∈2D)                           if t∉D.

Here 2D={2d:d∈D}. The off-difference coefficient 2/3 is optimal. For every odd m≥3 the construction below has n=3m+1, t=1 outside D, and r(1)=2m=floor(2n/3). The endpoint repetitions matter for this value.

## Signal and upper bound

For t=a−b with a,b∈F distinct, S∩(S+t)=a+F. In fact if x+y−u−v=a−b then the triple multisets {x,y,b} and {u,v,a} agree. Since a≠b, the pair {x,y} contains a. The reverse containment is immediate.

For t∉D, each site counted by r produces exactly one record (unordered positive pair, unordered negative pair) with positive sum minus negative sum t. Two different records cannot share a positive endpoint, and cannot share a negative endpoint, by the same-sign matching lemma of [FourTermShiftMatching.lean](FourTermShiftMatching.lean). If p records have a repeated positive entry and q have a repeated negative entry, the occupied positive and negative vertices give 2r−p≤n and 2r−q≤n. At most one record has both entries repeated on both sides: t=2(a−b) determines its directed difference uniquely, and requires t∈2D. Thus p+q≤r+1_(t∈2D). Combining gives the bound. If all pair sums are instead formed with distinct summands, off-difference counts are at most floor((n−1)/2) when nonzero: equality 2r=n would use all vertices once on each side and force rt=0. The true-difference count for that convention is n−2.

## Fixed unit shift attaining the coefficient

Fix odd m≥3. First regard b_0,...,b_(m−1) and x_(−1) as independent rational parameters. For j=0,...,2m−1 recursively define a further 2m affine-linear parameters by

    x_j = 2 b_(j mod m) − x_(j−1) + (−1)^(j+1).

The 3m+1 formal elements are the m centers b_i and the 2m+1 path entries x_(−1),...,x_(2m−1). At even j they satisfy 2b_(j mod m)−x_(j−1)−x_j=1; at odd j the negative of that expression equals 1. These are 2m distinct ordered pair-sum records: center indices differ for same-parity rows, opposite-parity rows have the doubled pair on different sides, and all formal elements are distinct as shown next.

Let B be the 2m by (3m+1) matrix of these signed row coefficients. Its rows are independent, as the recursion successively eliminates x_0,...,x_(2m−1). Its real solution space Bv=1 is exactly the affine family above. If a linear expression z·v in the formal elements is a fixed constant h on this family, then z=Bᵀc and h=Σc_j for some real c. This is elementary row-space duality, since z vanishes on the kernel of B after subtracting two solutions.

Make a cycle on the 2m row vertices in their consecutive order. Give its edges weight one, and join j with j+m (indices modulo 2m) by matching edges of weight two. The matching joins opposite parities since m is odd. Subdivide the closing ordinary cycle edge by a new ground vertex g of potential c_g=0. The ordinary edges now correspond to the 2m+1 entries x_j and the matching edges correspond to the m centers. For each coordinate e of Bᵀc, its absolute value is its edge weight times |c_u−c_v|: consecutive row signs on a path entry are opposite, the two occurrences of a center are opposite with coefficient two, and boundary path entries meet the ground vertex. Thus integral z forces all potentials c_j to be integers, by walking along the ordinary connected path from ground.

Every nonempty proper subset W of the original row vertices has weighted boundary at least four in the subdivided graph. On the original cycle at least two ordinary edges cross. If exactly two cross, W is a consecutive arc, as is its complement. The shorter arc has length at most m, so each antipodal mate of one of its vertices lies outside that arc. At least one weight-two matching edge therefore also crosses. Replacing the closing edge by two edges through ground can only increase the boundary of W. If the ordinary cycle already has at least four crossings, the conclusion is immediate.

If a nonzero integral z=Bᵀc has h=0, the nonzero integral potentials c have both positive and negative entries. Their positive and negative sets are nonempty proper row subsets. The total weighted variation Σ_e |z_e| dominates the sum of their two weighted boundaries: on edges between opposite signs the magnitude of the integer jump is at least two, and it is at least one at the other sign boundaries. Hence Σ|z_e|≥8. A nontrivial equality of three-term sums would have h=0 and Σ|z_e|≤6. This excludes all such equalities, including equality of distinct individual elements. If z is a single directed coordinate difference and z·v=1, its norm is 2 and Σc_j=1. A nonconstant integral potential on the original vertices has some nonempty proper positive-height or negative-height level set with boundary at least four, impossible for variation 2. If c is constant on all original vertices then Σc_j is a multiple of 2m, also impossible. Thus 1 is not a difference of two formal elements.

To realize all assertions over the actual integers, choose K=24m+25, set x_(−1)=K and b_i=K^(i+2), use the recurrence with unit constant, and translate all elements so the minimum becomes 1. In each x_j each center parameter has integer coefficient of absolute value at most two: its possible second occurrence is m steps later with opposite alternating coefficient. The initial parameter has coefficient ±1 and the constant has absolute value at most 2m. Consequently all coefficients in a difference of two three-term sums, including its constant, have absolute value <K. The same holds for a directed difference minus one. Vanishing after substitution at these distinct powers of K forces every coefficient, beginning with the constant, to vanish by successive reduction modulo K. The previously proved affine restrictions therefore hold for the actual integer set. Together with the upper bound at the odd shift, this proves exact attainment.

## Recovering a set from noisy unordered pair sums

Suppose a finite set B of observed integer sites differs from S in k=|B△S| sites, counting insertions and deletions together. If

    k<(n−1)/6,

then B determines the original F uniquely, including its absolute translation and orientation. The exact recovery rule can be computationally expensive; the assertion is information-theoretic.

First infer n from the nearest triangular number to |B|, since |S|=n(n+1)/2 and the neighboring triangular numbers differ by at least n. Write i=|B outside S| and j=|S outside B|. Each removed site decreases any fixed nonzero shift count by at most two, and each inserted site increases it by at most two. Thus every true nonzero difference has observed count at least n−2j and every other shift has observed count at most (2n+1)/3+2i. The two bounds are strictly separated by the assumption on i+j. Select the n(n−1) highest-scoring nonzero signed shifts; these recover precisely D without 0. Their true counts are positive, so one only needs differences realized by B. The reconstruction by cliques described in [DenseDifferencePatterns.md](DenseDifferencePatterns.md) then gives F up to translation and reflection. For example, enumerate n-point cliques containing zero inside the recovered finite D. At least one exists; each has to be a full translated or reflected copy.

Finally choose the absolute affine copy whose pair-sum set has maximum overlap with B. Any nontrivial translation gives pair-sum overlap at most n with S by the shift theorem. For a reflected copy, the intersection with S is S∩(h−S) for some h. Every four-term multiset of F with sum h has vertex support disjoint from that of every other such multiset by B₃ cancellation. One four-multiset with k distinct vertices splits into at most floor(3k/2) distinct two-sums: the respective maxima for k=1,2,3,4 are 1,3,4,6. Therefore the reflected overlap is at most floor(3n/2). The correct copy has at least |S|−j observed matches; a wrong copy has at most 3n/2+i. For n≥3 these are strictly separated since |S|−3n/2=n(n−2)/2>k. For n=2 the hypothesis requires k=0 and the smallest and largest observed pair sums immediately give both vertices. Candidate translations with at least one match form a finite set. A uniform recovery guarantee for k=n is impossible: two n-element B₃ extensions by different single elements of a common (n−1)-element prefix can both give the unaltered pair-sum set of that prefix after exactly n deletions.

[verify_pair_sum_shift_gap.py](verify_pair_sum_shift_gap.py) checks 6,412 shifts of 360 finite B₃ sets, 17,466 nontrivial cuts on the first three antipodal graphs, and the eleven explicit integer extremizers m=3,5,...,23, through n=70 and r(1)=46. This is a finite four-term obstruction and reconstruction result; the unrestricted lower-density theorem is still open here.
